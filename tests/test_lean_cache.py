"""Portable cache transport tests. Fake Lean metadata is not proof evidence."""
from __future__ import annotations

import contextlib
import copy
import importlib.util
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import types
import unittest
from unittest import mock


TOOL = Path(__file__).resolve().parents[1] / "tools" / "lean_cache.py"
spec = importlib.util.spec_from_file_location("lean_cache_under_test", TOOL)
cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cache)


class CacheTransportTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="lean-cache-core-test-")
        self.base = Path(self.temp.name)
        self.source = self.base / "source"
        self.target = self.base / "target"
        self.source.mkdir()
        self.target.mkdir()
        self.libdir = self.base / "toolchain" / "lib" / "lean"
        self.libdir.mkdir(parents=True)
        self.dependencies = {"Demo.Main": ["Demo.Dep"], "Demo.Dep": []}
        self.run_calls = []
        for root in (self.source, self.target):
            (root / "lean-toolchain").write_text("leanprover/lean4:v-test\n")
            (root / "lakefile.toml").write_text('name = "demo"\n')
        self.write(self.source / "cache/Demo/Main.olean", os.urandom(8192))
        self.write(self.source / "cache/Demo/Main.olean.private", os.urandom(777))
        self.write(self.source / "cache/Demo/Main.olean.server", os.urandom(333))
        self.write(self.source / "cache/Demo/Main.ilean", b"editor metadata")
        self.write(self.source / "cache/Demo/Dep.olean", os.urandom(2048))
        self.write(self.source / "src/Demo/Main.lean", b"import Demo.Dep\n")
        self.write(self.source / "src/Demo/Dep.lean", b"def dep : Nat := 1\n")
        self.write(self.source / "evidence/receipt.json", b'{"status":"PASS","historical":true}\n')
        self.patcher = mock.patch.object(cache, "run", side_effect=self.fake_run)
        self.patcher.start()
        self.addCleanup(self.patcher.stop)
        self.addCleanup(self.temp.cleanup)

    @staticmethod
    def write(path, data):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    def fake_run(self, command, *, cwd, env=None, input_text=None, timeout=120):
        command = list(map(str, command))
        self.run_calls.append((command, str(cwd), input_text))
        if "--run" in command:
            root = Path(cwd)
            found = []
            for arg in command[3:]:
                rel = Path(arg).relative_to(root / "cache").as_posix()
                module = rel.split(".olean", 1)[0].replace("/", ".")
                for name in self.dependencies[module]:
                    if name not in found:
                        found.append(name)
            return json.dumps(found)
        return "fixture process completed"

    def context(self, root, *, identity="test-toolchain", modules=None, evidence=True):
        ctx = cache.Context.__new__(cache.Context)
        ctx.project = root
        ctx.roots = {"project": root}
        ctx.search = ["project:cache"]
        ctx.search_dirs = [root / "cache"]
        ctx.sources = ["project:src"]
        ctx.source_dirs = [root / "src"]
        ctx.libdir = self.libdir
        ctx.lean = "fake-lean"
        ctx.helper = TOOL.with_name("lean_cache_imports.lean")
        ctx.env = {"LEAN_PATH": str(root / "cache")}
        ctx.config = {
            "schema": cache.CONFIG_SCHEMA,
            "roots": {"project": "."},
            "search_path": ctx.search,
            "source_roots": ctx.sources,
            "modules": ["Demo.Main"] if modules is None else modules,
            "evidence": ["project:evidence"] if evidence else [],
        }
        ctx.metadata = lambda: {
            "identity": {
                "fixture_runtime": identity,
                "controls": {name: cache.sha256(root / name)
                             for name in ("lean-toolchain", "lakefile.toml")},
            },
            "provenance": {"root_commits": {"project": None}},
        }
        ctx.resolve_module = lambda name: root / "cache" / (name.replace(".", "/") + ".olean")
        return ctx

    def make_bundle(self, name="bundle"):
        bundle = self.base / name
        result = cache.backup(self.context(self.source), bundle, 1024)
        return bundle, result

    @staticmethod
    def refresh_sums(bundle):
        manifest = cache.read_json(bundle / "manifest.json")
        for row in manifest["chunks"]:
            file = bundle / row["path"]
            row["size"] = file.stat().st_size
            row["sha256"] = cache.sha256(file)
        cache.write_json(bundle / "manifest.json", manifest)
        rows = [(cache.sha256(bundle / "manifest.json"), "manifest.json")]
        rows += [(row["sha256"], row["path"]) for row in manifest["chunks"]]
        (bundle / "SHA256SUMS").write_text("".join(f"{h}  {p}\n" for h, p in rows))
        return manifest

    def rewrite_archive(self, bundle, transform):
        manifest = cache.read_json(bundle / "manifest.json")
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w:gz", format=tarfile.PAX_FORMAT) as archive:
            for entry in manifest["entries"]:
                info = tarfile.TarInfo(entry["path"])
                raw = self.context(self.source).destination(entry["path"]).read_bytes()
                info.size = len(raw)
                for transformed, payload in transform(info, raw):
                    archive.addfile(transformed, io.BytesIO(payload) if transformed.isfile() else None)
        for row in manifest["chunks"]:
            (bundle / row["path"]).unlink()
        path = "objects.tar.gz.part00000"
        (bundle / path).write_bytes(buf.getvalue())
        manifest["chunks"] = [{"path": path, "size": 1, "sha256": "0" * 64}]
        cache.write_json(bundle / "manifest.json", manifest)
        self.refresh_sums(bundle)

    def test_roundtrip_chunks_sidecars_sources_and_idempotent_restore(self):
        bundle, result = self.make_bundle()
        self.assertGreater(result["chunks"], 2)
        self.assertFalse(result["lean_verified"])
        self.assertFalse(result["kernel_verified"])
        manifest = cache.verify_archive(bundle, result["manifest_sha256"])
        self.assertEqual({m["module"] for m in manifest["modules"]}, {"Demo.Main", "Demo.Dep"})
        self.assertTrue(all(m["source_binding"] == "observed_not_recompiled" for m in manifest["modules"]))
        entry_paths = {e["path"] for e in manifest["entries"]}
        self.assertIn("project/cache/Demo/Main.olean.private", entry_paths)
        self.assertIn("project/cache/Demo/Main.olean.server", entry_paths)
        restored = cache.restore(self.context(self.target), bundle)
        self.assertEqual(restored["status"], "RESTORED")
        self.assertFalse(restored["lean_verified"])
        self.assertFalse(restored["kernel_verified"])
        for row in manifest["entries"]:
            self.assertEqual(cache.sha256(self.context(self.target).destination(row["path"])), row["sha256"])
        again = cache.restore(self.context(self.target), bundle)
        self.assertEqual(again["installed"], 0)
        self.assertEqual(again["reused"], len(manifest["entries"]))
        self.assertFalse(list(self.target.glob(".lean-cache-stage-*")))

    def test_missing_transitive_object_fails_before_publishing(self):
        (self.source / "cache/Demo/Dep.olean").unlink()
        output = self.base / "missing-output"
        with self.assertRaises(cache.CacheError):
            cache.backup(self.context(self.source), output, 1024)
        self.assertFalse(output.exists())

    def test_missing_or_corrupt_chunk_fails_without_target_writes(self):
        for mutation in ("missing", "corrupt"):
            with self.subTest(mutation=mutation):
                bundle, _ = self.make_bundle(mutation)
                chunk = sorted(bundle.glob("objects.tar.gz.part*"))[-1]
                if mutation == "missing":
                    chunk.unlink()
                else:
                    chunk.write_bytes(b"broken")
                with self.assertRaises(cache.CacheError):
                    cache.restore(self.context(self.target), bundle)
                self.assertFalse((self.target / "cache").exists())

    def test_object_corruption_with_updated_chunk_hash_is_detected(self):
        bundle, _ = self.make_bundle()
        def corrupt(info, raw):
            if info.name.endswith("Main.olean"):
                raw = bytes([raw[0] ^ 1]) + raw[1:]
            return [(info, raw)]
        self.rewrite_archive(bundle, corrupt)
        with self.assertRaisesRegex(cache.CacheError, "SHA-256 mismatch"):
            cache.restore(self.context(self.target), bundle)
        self.assertFalse((self.target / "cache").exists())
        self.assertFalse(list(self.target.glob(".lean-cache-stage-*")))

    def test_conflicting_target_keeps_every_existing_byte(self):
        bundle, _ = self.make_bundle()
        conflict = self.target / "cache/Demo/Main.olean"
        self.write(conflict, b"newer local work")
        with self.assertRaisesRegex(cache.CacheError, "no files overwritten"):
            cache.restore(self.context(self.target), bundle)
        self.assertEqual(conflict.read_bytes(), b"newer local work")
        self.assertFalse((self.target / "cache/Demo/Dep.olean").exists())

    def test_toolchain_and_control_mismatch_refuse_restore(self):
        bundle, _ = self.make_bundle()
        with self.assertRaisesRegex(cache.CacheError, "mismatch"):
            cache.restore(self.context(self.target, identity="other"), bundle)
        (self.target / "lean-toolchain").write_text("different Lean\n")
        with self.assertRaisesRegex(cache.CacheError, "mismatch"):
            cache.restore(self.context(self.target), bundle)
        self.assertFalse((self.target / "cache").exists())

    def test_low_disk_space_refuses_backup_and_restore(self):
        bundle, _ = self.make_bundle()
        low_space = types.SimpleNamespace(free=1, used=1000, total=1001)
        with mock.patch.object(cache.shutil, "disk_usage", return_value=low_space):
            with self.assertRaisesRegex(cache.CacheError, "archive space"):
                cache.backup(self.context(self.source), self.base / "low-space", 1024)
            with self.assertRaisesRegex(cache.CacheError, "restore space"):
                cache.restore(self.context(self.target), bundle)
        self.assertFalse((self.base / "low-space").exists())
        self.assertFalse((self.target / "cache").exists())

    def test_manifest_pin_and_duplicate_keys_rejected(self):
        bundle, _ = self.make_bundle()
        with self.assertRaisesRegex(cache.CacheError, "pin mismatch"):
            cache.verify_archive(bundle, "0" * 64)
        path = bundle / "manifest.json"
        path.write_text('{"schema":"lean-cache-v1",' + path.read_text()[1:])
        with self.assertRaisesRegex(cache.CacheError, "duplicate JSON key"):
            cache.verify_archive(bundle)

    def test_manifest_traversal_and_absolute_paths_rejected(self):
        bundle, _ = self.make_bundle()
        original = cache.read_json(bundle / "manifest.json")
        for path in ("project/../escape", "/tmp/escape", "project/a//b", "project/.git/config", "project/a\\b"):
            with self.subTest(path=path):
                manifest = copy.deepcopy(original)
                manifest["entries"][0]["path"] = path
                cache.write_json(bundle / "manifest.json", manifest)
                self.refresh_sums(bundle)
                with self.assertRaises(cache.CacheError):
                    cache.verify_archive(bundle)

    def test_nonregular_and_duplicate_tar_members_rejected(self):
        for mode in ("symlink", "hardlink", "duplicate", "unlisted"):
            with self.subTest(mode=mode):
                bundle, _ = self.make_bundle(mode)
                first = [True]
                def transform(info, raw):
                    if not first[0]:
                        return [(info, raw)]
                    first[0] = False
                    if mode in ("symlink", "hardlink"):
                        info.type = tarfile.SYMTYPE if mode == "symlink" else tarfile.LNKTYPE
                        info.linkname = "../../outside"
                        info.size = 0
                        return [(info, b"")]
                    if mode == "duplicate":
                        return [(info, raw), (copy.copy(info), raw)]
                    info.name = "project/unlisted.olean"
                    return [(info, raw)]
                self.rewrite_archive(bundle, transform)
                with self.assertRaises(cache.CacheError):
                    cache.restore(self.context(self.target), bundle)
                self.assertFalse((self.target / "cache").exists())

    def test_source_and_target_symlinks_rejected(self):
        bundle, _ = self.make_bundle()
        main = self.source / "cache/Demo/Main.olean"
        outside = self.base / "external.olean"
        main.rename(outside)
        main.symlink_to(outside)
        with self.assertRaisesRegex(cache.CacheError, "symlink"):
            cache.backup(self.context(self.source), self.base / "link-source", 1024)
        external_dir = self.base / "outside-target"
        external_dir.mkdir()
        (self.target / "cache").symlink_to(external_dir, target_is_directory=True)
        with self.assertRaisesRegex(cache.CacheError, "symlink"):
            cache.restore(self.context(self.target), bundle)
        self.assertFalse(list(external_dir.iterdir()))

    def test_source_change_during_backup_is_rejected(self):
        addfile = tarfile.TarFile.addfile
        source = self.source / "cache/Demo/Main.olean"
        def change_after_read(archive, info, fileobj=None):
            result = addfile(archive, info, fileobj)
            if info.name.endswith("Main.olean"):
                data = source.read_bytes()
                source.write_bytes(bytes([data[0] ^ 1]) + data[1:])
            return result
        with mock.patch.object(tarfile.TarFile, "addfile", new=change_after_read):
            with self.assertRaisesRegex(cache.CacheError, "changed while backing up"):
                cache.backup(self.context(self.source), self.base / "changing", 1024)
        self.assertFalse((self.base / "changing").exists())
        self.assertFalse(list(self.base.glob("changing.incomplete-*")))

    def test_receipts_alone_cannot_be_a_cache(self):
        ctx = self.context(self.source, modules=[])
        with self.assertRaisesRegex(cache.CacheError, "no actual cache"):
            cache.backup(ctx, self.base / "evidence-only", 1024)
        ctx.config["include"] = ["project:evidence"]
        with self.assertRaisesRegex(cache.CacheError, "no actual cache"):
            cache.backup(ctx, self.base / "logs-as-include", 1024)

    def test_named_roots_relocate_explicit_objects(self):
        source_overlay = self.base / "old-overlay"
        target_overlay = self.base / "new-overlay"
        self.write(source_overlay / "objects/Example.olean", b"explicit selected object")
        contexts = []
        for project, overlay in ((self.source, source_overlay), (self.target, target_overlay)):
            ctx = self.context(project, modules=[], evidence=False)
            ctx.roots["overlay"] = overlay
            ctx.search = ["overlay:objects"]
            ctx.search_dirs = [overlay / "objects"]
            ctx.config["include"] = ["overlay:objects"]
            contexts.append(ctx)
        bundle = self.base / "named-roots"
        cache.backup(contexts[0], bundle, 1024)
        result = cache.restore(contexts[1], bundle)
        self.assertEqual(result["status"], "RESTORED")
        self.assertEqual((target_overlay / "objects/Example.olean").read_bytes(), b"explicit selected object")
        manifest = cache.read_json(bundle / "manifest.json")
        self.assertEqual(manifest["scope"], "explicit_selected_files")
        self.assertFalse(result["lean_verified"])

    def test_identical_restore_works_with_no_free_disk(self):
        bundle, _ = self.make_bundle()
        ctx = self.context(self.target)
        cache.restore(ctx, bundle)
        with mock.patch.object(cache.shutil, "disk_usage", side_effect=AssertionError("no disk reservation needed")):
            again = cache.restore(ctx, bundle)
        self.assertEqual(again["installed"], 0)

    def test_toolchain_sidecar_is_bound_and_rechecked(self):
        self.dependencies["Demo.Dep"] = ["Init.Core"]
        self.write(self.libdir / "Init/Core.olean", b"fixed toolchain object")
        self.write(self.libdir / "Init/Core.olean.private", b"fixed private data")
        ctx = self.context(self.source)
        old_resolver = ctx.resolve_module
        ctx.resolve_module = lambda name: self.libdir / "Init/Core.olean" if name == "Init.Core" else old_resolver(name)
        bundle = self.base / "external-toolchain"
        cache.backup(ctx, bundle, 1024)
        manifest = cache.read_json(bundle / "manifest.json")
        self.assertEqual({r["path"] for r in manifest["external_toolchain_objects"]},
                         {"Init/Core.olean", "Init/Core.olean.private"})
        (self.libdir / "Init/Core.olean.private").write_bytes(b"other toolchain data")
        with self.assertRaisesRegex(cache.CacheError, "toolchain import object mismatch"):
            cache.restore(self.context(self.target), bundle)

    def test_verification_states_separate_bytes_imports_and_kernel(self):
        bundle, _ = self.make_bundle()
        ctx = self.context(self.target)
        incomplete = cache.verify_target(ctx, bundle)
        self.assertEqual(incomplete["status"], "INCOMPLETE")
        cache.restore(ctx, bundle)
        plain = cache.verify_target(ctx, bundle)
        self.assertEqual(plain["status"], "OBJECTS_VERIFIED")
        self.assertFalse(plain["lean_verified"])
        self.assertFalse(plain["kernel_verified"])
        self.assertEqual(plain["checks"], [])
        imported = cache.verify_target(ctx, bundle, import_check=True)
        self.assertEqual(imported["status"], "IMPORT_VERIFIED")
        self.assertTrue(imported["lean_verified"])
        self.assertFalse(imported["kernel_verified"])
        checker = self.base / "fixture-leanchecker"
        checker.write_text("fixture; never executed")
        ctx.config["leanchecker"] = str(checker)
        checked = cache.verify_target(ctx, bundle, kernel=True)
        self.assertEqual(checked["status"], "KERNEL_RECHECKED")
        self.assertTrue(checked["kernel_verified"])
        self.assertTrue(any(c["kind"] == "leanchecker" for c in checked["checks"]))

    def test_changed_module_resolution_rejected_even_with_matching_bytes(self):
        bundle, _ = self.make_bundle()
        ctx = self.context(self.target)
        cache.restore(ctx, bundle)
        alternate = self.target / "alternate/Demo/Main.olean"
        self.write(alternate, (self.target / "cache/Demo/Main.olean").read_bytes())
        old_resolver = ctx.resolve_module
        ctx.resolve_module = lambda name: alternate if name == "Demo.Main" else old_resolver(name)
        with self.assertRaisesRegex(cache.CacheError, "resolution changed"):
            cache.verify_target(ctx, bundle)

    def test_import_failure_cannot_be_reported_as_verified(self):
        bundle, _ = self.make_bundle()
        ctx = self.context(self.target)
        cache.restore(ctx, bundle)
        with mock.patch.object(cache, "run", side_effect=cache.CacheError("actual import failed")):
            with self.assertRaisesRegex(cache.CacheError, "actual import failed"):
                cache.verify_target(ctx, bundle, import_check=True)

    def test_report_cannot_overwrite_bundle_manifest(self):
        bundle, _ = self.make_bundle()
        manifest_path = bundle / "manifest.json"
        before = manifest_path.read_bytes()
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            code = cache.main(["inspect", "--bundle", str(bundle), "--report", str(manifest_path)])
        self.assertEqual(code, 2)
        self.assertEqual(manifest_path.read_bytes(), before)


if __name__ == "__main__":
    unittest.main()
