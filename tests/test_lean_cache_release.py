"""Offline tests of transfer integrity and failure behavior, using a fake gh process."""
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "tools" / "lean_cache_release.py"
spec = importlib.util.spec_from_file_location("lean_cache_release", SCRIPT)
cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cache)


def h(data):
    return hashlib.sha256(data).hexdigest()


def make_bundle(root):
    root.mkdir(parents=True)
    objects = {"objects.tar.gz.part00000": b"first chunk bytes",
               "objects.tar.gz.part00001": b"second chunk bytes"}
    manifest = {"schema": "lean-cache-v1", "chunks": [
        {"path": name, "size": len(data), "sha256": h(data)}
        for name, data in objects.items()], "entries": [{"path": ".lake/build/lib/lean/A.olean"}]}
    objects["manifest.json"] = json.dumps(manifest).encode()
    objects["SHA256SUMS"] = "".join(f"{h(data)}  {name}\n" for name, data in objects.items()).encode()
    for name, data in objects.items():
        (root / name).write_bytes(data)
    return objects


class FakeGH:
    def __init__(self, assets=None, status=200):
        self.assets = dict(assets or {})
        self.status = status
        self.calls = []
        self.corrupt_download = None
        self.page_size = 2

    def __call__(self, argv, **kwargs):
        self.calls.append(argv)
        assert argv[0] == "gh"
        assert kwargs.get("shell") is not True
        args = argv[1:]
        if args[0] == "api" and "--include" in args:
            data = {"id": 123, "html_url": "https://github.com/owner/repo/releases/tag/cache"}
            return subprocess.CompletedProcess(argv, 0 if self.status == 200 else 1,
                f"HTTP/2.0 {self.status} Status\nContent-Type: application/json\n\n{json.dumps(data)}", "")
        if args[0] == "api":
            assets = [{"name": n, "size": len(d)} for n, d in self.assets.items()]
            pages = [assets[i:i+self.page_size] for i in range(0, len(assets), self.page_size)] or [[]]
            return subprocess.CompletedProcess(argv, 0, "\n".join(json.dumps(p) for p in pages), "")
        if args[:2] == ["release", "create"]:
            self.status = 200
            return subprocess.CompletedProcess(argv, 0, "", "")
        if args[:2] == ["release", "upload"]:
            file = Path(args[3])
            if file.name in self.assets:
                return subprocess.CompletedProcess(argv, 1, "", "asset exists")
            self.assets[file.name] = file.read_bytes()
            return subprocess.CompletedProcess(argv, 0, "", "")
        if args[:2] == ["release", "download"]:
            name = args[args.index("--pattern")+1]
            output = Path(args[args.index("--output")+1])
            if name not in self.assets:
                return subprocess.CompletedProcess(argv, 1, "", "missing asset")
            output.write_bytes(b"corrupt" if name == self.corrupt_download else self.assets[name])
            return subprocess.CompletedProcess(argv, 0, "", "")
        raise AssertionError(f"unexpected gh call: {argv}")


class TransferTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.bundle = self.root / "bundle"
        self.assets = make_bundle(self.bundle)

    def using(self, fake):
        return patch.object(cache.subprocess, "run", side_effect=fake)

    def test_publish_and_readback_every_asset(self):
        fake = FakeGH(status=404)
        (self.bundle / "private.env").write_text("not uploaded")
        with self.using(fake):
            result = cache.publish(self.bundle, "owner/repo", "cache", "a"*40, True)
        self.assertEqual(result["status"], "TRANSFER_VERIFIED")
        self.assertEqual(set(fake.assets), set(self.assets))
        uploads = [a[4] for a in fake.calls if a[1:3] == ["release", "upload"]]
        self.assertEqual(Path(uploads[-1]).name, "manifest.json")
        self.assertFalse(any("--clobber" in call for call in fake.calls))
        self.assertEqual(len([a for a in fake.calls if a[1:3] == ["release", "download"]]), 4)
        self.assertFalse(result["lean_verified"])

    def test_publish_identical_skips_upload_after_download_verification(self):
        fake = FakeGH(self.assets)
        with self.using(fake):
            result = cache.publish(self.bundle, "owner/repo", "cache")
        self.assertEqual(len(result["skipped"]), 4)
        self.assertEqual(result["uploaded"], [])
        self.assertFalse(any(a[1:3] == ["release", "upload"] for a in fake.calls))

    def test_publish_conflict_does_not_upload_or_delete_anything(self):
        remote = {"objects.tar.gz.part00000": b"conflicting bytes"}
        fake = FakeGH(remote)
        with self.using(fake), self.assertRaises(cache.TransferError):
            cache.publish(self.bundle, "owner/repo", "cache")
        self.assertEqual(fake.assets, remote)
        self.assertFalse(any(a[1:3] in (["release", "upload"], ["release", "create"])
                             for a in fake.calls))

    def test_permission_failure_is_not_missing_release(self):
        fake = FakeGH(status=403)
        with self.using(fake), self.assertRaisesRegex(cache.TransferError, "HTTP 403"):
            cache.publish(self.bundle, "owner/repo", "cache", "a"*40)
        self.assertEqual(len(fake.calls), 1)

    def test_no_authentication_is_reported_without_login_attempt(self):
        response = subprocess.CompletedProcess(["gh"], 4, "", "To get started, run gh auth login")
        with patch.object(cache.subprocess, "run", return_value=response) as runner:
            with self.assertRaisesRegex(cache.TransferError, "authentication is unavailable"):
                cache.release_info("owner/repo", "cache")
        self.assertEqual(runner.call_count, 1)
        self.assertEqual(runner.call_args.args[0][1], "api")

    def test_missing_release_requires_exact_commit(self):
        fake = FakeGH(status=404)
        with self.using(fake), self.assertRaisesRegex(cache.TransferError, "exact"):
            cache.publish(self.bundle, "owner/repo", "cache", "dev")
        self.assertEqual(len(fake.calls), 1)

    def test_corrupt_local_asset_prevents_network_access(self):
        (self.bundle / "objects.tar.gz.part00000").write_bytes(b"damaged")
        fake = FakeGH()
        with self.using(fake), self.assertRaises(cache.TransferError):
            cache.publish(self.bundle, "owner/repo", "cache")
        self.assertEqual(fake.calls, [])

    def test_fetch_resume_skips_good_chunks_and_repairs_bad_chunk(self):
        output = self.root / "download"
        output.mkdir()
        (output / "objects.tar.gz.part00000").write_bytes(self.assets["objects.tar.gz.part00000"])
        (output / "objects.tar.gz.part00001").write_bytes(b"interrupted")
        (output / "unrelated.txt").write_text("keep")
        fake = FakeGH(self.assets)
        with self.using(fake):
            result = cache.fetch(output, "owner/repo", "cache", h(self.assets["manifest.json"]))
        self.assertIn("objects.tar.gz.part00000", result["skipped"])
        self.assertEqual((output / "unrelated.txt").read_text(), "keep")
        self.assertEqual(cache.read_bundle(output)["hashes"], cache.read_bundle(self.bundle)["hashes"])
        names = [a[a.index("--pattern")+1] for a in fake.calls if a[1:3] == ["release", "download"]]
        self.assertNotIn("objects.tar.gz.part00000", names)

    def test_fetch_corruption_does_not_replace_existing_chunk(self):
        output = self.root / "download"
        output.mkdir()
        (output / "objects.tar.gz.part00000").write_bytes(b"old bytes")
        fake = FakeGH(self.assets)
        fake.corrupt_download = "objects.tar.gz.part00000"
        with self.using(fake), self.assertRaisesRegex(cache.TransferError, "checksum"):
            cache.fetch(output, "owner/repo", "cache")
        self.assertEqual((output / "objects.tar.gz.part00000").read_bytes(), b"old bytes")
        self.assertFalse((output / "manifest.json").exists())

    def test_pinned_manifest_mismatch_rejected(self):
        fake = FakeGH(self.assets)
        with self.using(fake), self.assertRaisesRegex(cache.TransferError, "pinned"):
            cache.fetch(self.root / "download", "owner/repo", "cache", "0"*64)
        self.assertFalse((self.root / "download" / "manifest.json").exists())

    def test_reject_unsafe_chunk_path(self):
        manifest = json.loads((self.bundle / "manifest.json").read_text())
        manifest["chunks"][0]["path"] = "../../outside"
        (self.bundle / "manifest.json").write_text(json.dumps(manifest))
        with self.assertRaisesRegex(cache.TransferError, "asset name"):
            cache.read_bundle(self.bundle)

    def test_reject_unsafe_entry_path(self):
        for path in ("../outside", "/absolute", "x\\y", "a//b", "x/./y"):
            with self.subTest(path=path), self.assertRaises(cache.TransferError):
                cache.relative_path(path)

    def test_reject_duplicate_checksum(self):
        path = self.bundle / "SHA256SUMS"
        path.write_bytes(path.read_bytes() + path.read_bytes().splitlines(keepends=True)[0])
        with self.assertRaisesRegex(cache.TransferError, "duplicate"):
            cache.read_bundle(self.bundle)

    def test_reject_symlink_destination(self):
        outside = self.root / "outside"
        outside.mkdir()
        link = self.root / "link"
        link.symlink_to(outside, target_is_directory=True)
        fake = FakeGH(self.assets)
        with self.using(fake), self.assertRaisesRegex(cache.TransferError, "symbolic link"):
            cache.fetch(link, "owner/repo", "cache")
        self.assertEqual(fake.calls, [])

    def test_reject_symlink_asset(self):
        chunk = self.bundle / "objects.tar.gz.part00000"
        chunk.unlink()
        chunk.symlink_to(self.bundle / "objects.tar.gz.part00001")
        with self.assertRaisesRegex(cache.TransferError, "symbolic link"):
            cache.read_bundle(self.bundle)

    def test_fetch_rejects_another_bundle_directory(self):
        output = self.root / "download"
        output.mkdir()
        (output / "manifest.json").write_text("an earlier bundle")
        fake = FakeGH(self.assets)
        with self.using(fake), self.assertRaisesRegex(cache.TransferError, "different manifest"):
            cache.fetch(output, "owner/repo", "cache")
        self.assertEqual((output / "manifest.json").read_text(), "an earlier bundle")

    def test_reject_bad_cli_repository_and_tag(self):
        for repo, tag in [("../repo", "cache"), ("owner/repo/other", "cache"),
                          ("owner/repo", "--help"), ("owner/repo", "x\ny")]:
            with self.subTest(repo=repo, tag=tag), self.assertRaises(cache.TransferError):
                cache.check_location(repo, tag)


if __name__ == "__main__":
    unittest.main()
