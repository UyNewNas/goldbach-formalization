#!/usr/bin/env python3
"""Portable Lean cache snapshots. Python 3.10+, no third-party Python packages.

Cache integrity, compatible imports, and independent kernel replay are separate
results. Historical receipts are opaque evidence, never newly accepted proofs.
See docs/LEAN_CACHE.md for the configuration and recovery procedure.
"""
from __future__ import annotations

import argparse
import datetime as dt
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

SCHEMA = "lean-cache-v1"
CONFIG_SCHEMA = "lean-cache-config-v1"
BLOCK = 1024 * 1024
SIDECARS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir",
            ".ir.sig", ".trace", ".setup.json", ".hash", ".olean.hash",
            ".ilean.hash", ".ir.hash")


class CacheError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CacheError(message)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(BLOCK), b""):
            h.update(block)
    return h.hexdigest()


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key: {key}")
        result[key] = value
    return result


def read_json(path):
    with open(path, encoding="utf-8") as stream:
        return json.load(stream, object_pairs_hook=unique_keys)


def write_json(path, value):
    Path(path).write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n",
                          encoding="utf-8")


def report_path(path):
    path = Path(os.path.abspath(path))
    require(not path.exists() and not path.is_symlink(), f"report must be a new file: {path}")
    for parent in path.parents:
        require(not parent.is_symlink(), f"symlink report parent: {parent}")
    require(path.parent.is_dir(), f"report directory does not exist: {path.parent}")
    return path


def relative(value, allow_dot=False):
    require(isinstance(value, str) and value and "\\" not in value and
            not any(ord(c) < 32 for c in value), f"unsafe path: {value!r}")
    if allow_dot and value == ".":
        return value
    p = PurePosixPath(value)
    require(not p.is_absolute() and str(p) == value and
            all(x not in (".", "..", ".git") and ":" not in x for x in p.parts),
            f"unsafe path: {value!r}")
    return value


def regular(path):
    require(path.is_file() and not path.is_symlink(), f"not a regular file: {path}")


def run(command, *, cwd, env=None, input_text=None, timeout=120):
    result = subprocess.run([str(x) for x in command], cwd=cwd, env=env,
                            input=input_text, capture_output=True, text=True,
                            timeout=timeout)
    require(result.returncode == 0,
            f"command failed ({result.returncode}): {command[0]}\n"
            + (result.stdout + result.stderr)[-12000:])
    return result.stdout.strip()


def git_head(path):
    try:
        top = run(["git", "rev-parse", "--show-toplevel"], cwd=path)
        if Path(top).resolve() != path.resolve():
            return None
        return run(["git", "rev-parse", "HEAD"], cwd=path)
    except (CacheError, FileNotFoundError):
        return None


class Context:
    def __init__(self, config, project, lean=None):
        require(config.get("schema") == CONFIG_SCHEMA, "unsupported config schema")
        self.config = config
        self.project = Path(project).resolve()
        require(self.project.is_dir(), f"missing project: {self.project}")
        roots = config.get("roots", {"project": "."})
        require(isinstance(roots, dict) and "project" in roots, "roots must contain project")
        self.roots = {}
        for key, value in roots.items():
            require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", key) and key != "toolchain",
                    f"invalid root name: {key}")
            self.roots[key] = (self.project / value).resolve()
        require(self.roots["project"] == self.project, "project root must map to --project")
        require(len(set(self.roots.values())) == len(self.roots), "duplicate physical roots")
        self.search = config.get("search_path", ["project:.lake/build/lib/lean"])
        require(isinstance(self.search, list) and self.search, "search_path must be nonempty")
        self.search_dirs = [self.label(x) for x in self.search]
        self.sources = config.get("source_roots", ["project:."])
        self.source_dirs = [self.label(x) for x in self.sources]
        executable = lean or config.get("lean") or "lean"
        located = shutil.which(executable)
        require(located, f"Lean executable unavailable: {executable}")
        # Keep the invocation path: elan may be a shared multi-command executable.
        self.lean = str(Path(located).absolute())
        self.env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, self.search_dirs))}
        self.env["PATH"] = str(Path(self.lean).parent) + os.pathsep + os.environ.get("PATH", "")
        self.libdir = Path(run([self.lean, "--print-libdir"], cwd=self.project,
                               env=self.env)).resolve()
        self.helper = Path(__file__).with_name("lean_cache_imports.lean")

    def label(self, label):
        require(isinstance(label, str) and ":" in label, f"expected root:path: {label!r}")
        name, rel = label.split(":", 1)
        require(name in self.roots, f"unknown root: {name}")
        relative(rel, allow_dot=True)
        return self.roots[name] / rel

    def encode(self, path):
        path = Path(os.path.abspath(path))
        for name, root in sorted(self.roots.items(), key=lambda p: len(str(p[1])), reverse=True):
            if path.is_relative_to(root):
                rel = path.relative_to(root).as_posix()
                require(rel != ".", "cannot archive a root directory as a file")
                return name + "/" + relative(rel)
        raise CacheError(f"file outside configured roots: {path}; add an explicit root mapping")

    def destination(self, key):
        relative(key)
        name, sep, rel = key.partition("/")
        require(sep and name in self.roots, f"unknown archive root: {key}")
        base = self.roots[name]
        path = base / rel
        self.no_links(path, base)
        return path

    @staticmethod
    def no_links(path, base):
        require(path.is_relative_to(base), f"path outside root: {path}")
        cur = base
        require(not cur.is_symlink(), f"symlink root: {cur}")
        for part in path.relative_to(base).parts:
            cur = cur / part
            require(not cur.is_symlink(), f"symlink in archive/target path: {cur}")

    def metadata(self):
        controls = {}
        for filename in ("lean-toolchain", "lake-manifest.json", "lakefile.lean", "lakefile.toml"):
            path = self.project / filename
            if path.exists():
                regular(path)
                controls[filename] = sha256(path)
        require("lean-toolchain" in controls, "project must have lean-toolchain")
        require("lakefile.lean" in controls or "lakefile.toml" in controls,
                "project must have a Lake configuration")
        dependencies = {}
        lock = self.project / "lake-manifest.json"
        if lock.exists():
            manifest = read_json(lock)
            for package in manifest.get("packages", []):
                if package.get("type") != "git":
                    continue
                name, revision = package["name"], package["rev"]
                explicit = self.config.get("dependency_roots", {}).get(name)
                path = self.label(explicit) if explicit else self.project / ".lake/packages" / name
                actual = git_head(path) if path.is_dir() else None
                require(actual == revision, f"dependency pin mismatch: {name}: expected {revision}, got {actual}; "
                        "provide dependency_roots for external package checkouts")
                dependencies[name] = revision
        version = run([self.lean, "--version"], cwd=self.project, env=self.env)
        pin = (self.project / "lean-toolchain").read_text(encoding="utf-8").strip()
        tag = re.fullmatch(r"leanprover/lean4:v(.+)", pin)
        if tag:
            actual_version = run([self.lean, "--short-version"], cwd=self.project, env=self.env)
            require(actual_version == tag.group(1), f"lean-toolchain expects {pin}, compiler reports {actual_version}")
        # Hash the real toolchain executable, not just an elan dispatch shim.
        actual_lean = self.libdir.parent.parent / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        require(actual_lean.is_file(), f"cannot identify actual toolchain binary: {actual_lean}")
        identity = {"lean_version": version, "lean_sha256": sha256(actual_lean),
                    "os": platform.system(), "arch": platform.machine(),
                    "controls": controls, "dependency_revisions": dependencies}
        return {"identity": identity,
                "provenance": {"root_commits": {k: git_head(v) if v.is_dir() else None
                                                for k, v in self.roots.items()}}}

    def resolve_module(self, module):
        validate_module(module)
        output = run([self.lean, "--deps", "--stdin"], cwd=self.project, env=self.env,
                     input_text=f"import {module}\n")
        suffix = module.replace(".", "/") + ".olean"
        paths = [Path(line.strip()) for line in output.splitlines()
                 if line.strip().replace("\\", "/").endswith("/" + suffix)]
        require(paths, f"Lean did not resolve module: {module}")
        path = paths[-1]
        if not path.is_absolute():
            path = self.project / path
        require(path.is_file(), f"Lean-selected object missing: {module}: {path}; "
                "an earlier package directory can shadow a later cache")
        return path


def validate_module(module):
    require(isinstance(module, str) and module and
            all(part.replace("'", "_").isidentifier() for part in module.split(".")),
            f"unsupported module name: {module!r}")


def collect(context):
    selected = {}
    modules = []
    external = {}

    def add(path, role):
        key = context.encode(path)
        path = context.destination(key)
        regular(path)
        require(path.name not in (".env", "credentials", "id_rsa", "id_ed25519")
                and not path.name.endswith((".pem", ".key")), f"refusing sensitive file: {key}")
        old = selected.get(key)
        if old:
            return key
        selected[key] = {"path": key, "size": path.stat().st_size,
                         "sha256": sha256(path), "mode": 0o644, "role": role}
        return key

    for filename in context.metadata()["identity"]["controls"]:
        add(context.project / filename, "control")
    for kind in ("include", "evidence"):
        for label in context.config.get(kind, []):
            path = context.label(label)
            require(path.exists(), f"missing selected path: {label}")
            context.destination(context.encode(path))
            if path.is_dir():
                for parent, dirs, files in os.walk(path, followlinks=False):
                    for name in dirs:
                        require(not (Path(parent) / name).is_symlink(), f"symlink directory: {parent}/{name}")
                        require(name != ".git", "never archive a Git directory")
                    for name in sorted(files):
                        add(Path(parent) / name, "evidence" if kind == "evidence" else "selected")
            else:
                add(path, "evidence" if kind == "evidence" else "selected")
    pending = list(context.config.get("modules", []))
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        obj = context.resolve_module(module)
        if obj.resolve().is_relative_to(context.libdir):
            stem = str(obj.resolve())[:-len(".olean")]
            for suffix in SIDECARS:
                sidecar = Path(stem + suffix)
                if sidecar.is_file():
                    key = sidecar.relative_to(context.libdir).as_posix()
                    external[key] = {"path": key, "size": sidecar.stat().st_size, "sha256": sha256(sidecar)}
            continue
        key = add(obj, "object")
        stem = str(obj)[:-len(".olean")]
        parts = []
        for extension in SIDECARS:
            sidecar = Path(stem + extension)
            if sidecar.exists():
                add(sidecar, "object")
                if extension.startswith(".olean") and not extension.endswith(".hash"):
                    parts.append(sidecar)
        require(context.helper.is_file(), "missing lean_cache_imports.lean companion")
        output = run([context.lean, "--run", context.helper, *parts], cwd=context.project,
                     env={**context.env, "LEAN_PATH": ""},
                     timeout=context.config.get("header_timeout", 300))
        dependencies = json.loads(output)
        require(isinstance(dependencies, list), "invalid compiled-import reader output")
        for dependency in dependencies:
            validate_module(dependency)
        pending.extend(dependencies)
        source_key = None
        rel = module.replace(".", "/") + ".lean"
        candidates = [Path(stem + ".lean")] + [p / rel for p in context.source_dirs]
        for candidate in candidates:
            if candidate.is_file():
                source_key = add(candidate, "source")
                break
        modules.append({"module": module, "object": key, "source": source_key,
                        "source_binding": "observed_not_recompiled" if source_key else "unavailable",
                        "imports": dependencies})
    require(any(e["path"].endswith(".olean") and e["role"] not in ("control", "source", "evidence")
                for e in selected.values()),
            "no actual cache objects selected; a manifest/receipt-only backup is not accepted")
    return sorted(selected.values(), key=lambda x: x["path"]), modules, list(external.values())


class SplitWriter:
    def __init__(self, directory, limit):
        self.directory, self.limit = directory, limit
        self.stream = None
        self.size = 0
        self.paths = []

    def write(self, data):
        view = memoryview(data)
        total = len(view)
        while view:
            if self.stream is None or self.size == self.limit:
                if self.stream:
                    self.stream.close()
                path = self.directory / f"objects.tar.gz.part{len(self.paths):05d}"
                self.paths.append(path)
                self.stream = open(path, "xb")
                self.size = 0
            count = min(len(view), self.limit - self.size)
            self.stream.write(view[:count])
            self.size += count
            view = view[count:]
        return total

    def flush(self):
        if self.stream:
            self.stream.flush()

    def close(self):
        if self.stream:
            self.stream.close()


class ChunkReader(io.RawIOBase):
    def __init__(self, paths):
        self.paths = iter(paths)
        self.stream = None

    def readable(self):
        return True

    def readinto(self, buffer):
        while True:
            if self.stream is None:
                path = next(self.paths, None)
                if path is None:
                    return 0
                self.stream = open(path, "rb")
            count = self.stream.readinto(buffer)
            if count:
                return count
            self.stream.close()
            self.stream = None

    def close(self):
        if self.stream:
            self.stream.close()
        super().close()


def backup(context, output, chunk_bytes):
    output = Path(output).absolute()
    require(not output.exists() and not output.is_symlink(), f"output already exists: {output}")
    require(1024 <= chunk_bytes <= 1024 * 1024 * 1024, "chunk size must be 1 KiB..1 GiB")
    metadata = context.metadata()
    entries, modules, external = collect(context)
    output.parent.mkdir(parents=True, exist_ok=True)
    total = sum(e["size"] for e in entries)
    # gzip worst-case expansion plus tar headers and a small working margin.
    budget = total + total // 500 + len(entries) * 2048 + 2 * BLOCK
    require(shutil.disk_usage(output.parent).free >= budget,
            f"insufficient archive space: need approximately {budget} bytes")
    temp = Path(tempfile.mkdtemp(prefix=output.name + ".incomplete-", dir=output.parent))
    try:
        split = SplitWriter(temp, chunk_bytes)
        try:
            with gzip.GzipFile(filename="", mode="wb", fileobj=split, mtime=0, compresslevel=1) as compressed:
                with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as archive:
                    for entry in entries:
                        path = context.destination(entry["path"])
                        info = tarfile.TarInfo(entry["path"])
                        info.size, info.mode, info.mtime = entry["size"], entry["mode"], 0
                        with open(path, "rb") as stream:
                            archive.addfile(info, stream)
        finally:
            split.close()
        for entry in entries:
            path = context.destination(entry["path"])
            require(path.stat().st_size == entry["size"] and sha256(path) == entry["sha256"],
                    f"file changed while backing up: {entry['path']}; retry at a stable checkpoint")
        require(context.metadata()["identity"] == metadata["identity"], "environment changed during backup")
        chunks = [{"path": p.name, "size": p.stat().st_size, "sha256": sha256(p)} for p in split.paths]
        manifest = {"schema": SCHEMA, "created_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                    "context": metadata, "root_names": list(context.roots),
                    "search_path": context.search, "source_roots": context.sources,
                    "consumers": context.config.get("modules", []),
                    "scope": "compiled_module_imports" if modules else "explicit_selected_files",
                    "entries": entries, "modules": modules, "external_toolchain_objects": external,
                    "chunks": chunks, "total_bytes": total,
                    "evidence_policy": "preserved_bytes_only_no_new_proof_credit"}
        write_json(temp / "manifest.json", manifest)
        sums = [(sha256(temp / "manifest.json"), "manifest.json")] + [(x["sha256"], x["path"]) for x in chunks]
        (temp / "SHA256SUMS").write_text("".join(f"{digest}  {name}\n" for digest, name in sums), encoding="utf-8")
        # Check the stored bytes, not just files read again after tar creation.
        verify_archive(temp)
        os.rename(temp, output)
        return {"status": "ARCHIVE_VERIFIED", "bundle": str(output), "files": len(entries),
                "modules": len(modules), "bytes": total, "chunks": len(chunks),
                "manifest_sha256": sha256(output / "manifest.json"),
                "lean_verified": False, "kernel_verified": False}
    except BaseException:
        shutil.rmtree(temp, ignore_errors=True)
        raise


def load_bundle(bundle, expected_sha=None):
    bundle = Path(bundle)
    require(bundle.is_dir() and not bundle.is_symlink(), f"invalid bundle directory: {bundle}")
    for name in ("manifest.json", "SHA256SUMS"):
        regular(bundle / name)
    digest = sha256(bundle / "manifest.json")
    if expected_sha:
        require(digest == expected_sha, "manifest SHA-256 pin mismatch")
    manifest = read_json(bundle / "manifest.json")
    require(manifest.get("schema") == SCHEMA, "unsupported archive schema")
    entries = manifest.get("entries")
    chunks = manifest.get("chunks")
    require(isinstance(entries, list) and entries and isinstance(chunks, list) and chunks,
            "archive needs entries and chunks")
    names = set()
    for entry in entries:
        path = relative(entry["path"])
        require("/" in path and path not in names, f"duplicate or unrooted entry: {path}")
        names.add(path)
        require(type(entry["size"]) is int and entry["size"] >= 0 and
                re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]), f"invalid entry: {path}")
        require(entry.get("mode", 0o644) == 0o644, f"unsupported file mode: {path}")
    expected = {"manifest.json": digest}
    for index, chunk in enumerate(chunks):
        name = chunk["path"]
        require(name == f"objects.tar.gz.part{index:05d}", f"invalid or out-of-order chunk: {name}")
        require(type(chunk["size"]) is int and chunk["size"] > 0 and
                re.fullmatch(r"[0-9a-f]{64}", chunk["sha256"]), f"invalid chunk: {name}")
        expected[name] = chunk["sha256"]
    actual = {}
    for line in (bundle / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64}) [ *](.+)", line)
        require(match is not None, "invalid SHA256SUMS line")
        digest_line, name = match.groups()
        require(name not in actual, f"duplicate checksum: {name}")
        actual[name] = digest_line
    require(actual == expected, "SHA256SUMS does not exactly match manifest and chunks")
    require(manifest.get("total_bytes") == sum(e["size"] for e in entries), "total size mismatch")
    for chunk in chunks:
        path = bundle / chunk["path"]
        regular(path)
        require(path.stat().st_size == chunk["size"] and sha256(path) == chunk["sha256"],
                f"missing, truncated or corrupt chunk: {chunk['path']}")
    return manifest


def extract_verified(bundle, manifest, stage=None):
    expected = {e["path"]: e for e in manifest["entries"]}
    seen = set()
    paths = [Path(bundle) / x["path"] for x in manifest["chunks"]]
    with ChunkReader(paths) as raw, io.BufferedReader(raw, BLOCK) as reader:
        with tarfile.open(fileobj=reader, mode="r|gz") as archive:
            for member in archive:
                name = relative(member.name)
                require(member.isfile() and name in expected and name not in seen,
                        f"unexpected/duplicate/nonregular archive member: {name}")
                entry = expected[name]
                require(member.size == entry["size"], f"archive member size mismatch: {name}")
                seen.add(name)
                output = None
                if stage is not None:
                    dest = stage / name
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    output = open(dest, "xb")
                digest, count = hashlib.sha256(), 0
                try:
                    with archive.extractfile(member) as stream:
                        for block in iter(lambda: stream.read(BLOCK), b""):
                            count += len(block)
                            require(count <= entry["size"], f"oversized archive member: {name}")
                            digest.update(block)
                            if output:
                                output.write(block)
                finally:
                    if output:
                        output.close()
                require(count == entry["size"] and digest.hexdigest() == entry["sha256"],
                        f"archive object SHA-256 mismatch: {name}")
    require(seen == set(expected), "archive is missing manifest entries: " + ", ".join(sorted(set(expected) - seen)[:20]))


def verify_archive(bundle, expected_sha=None):
    manifest = load_bundle(bundle, expected_sha)
    extract_verified(bundle, manifest)
    return manifest


def compatible(context, manifest):
    require(context.metadata()["identity"] == manifest["context"]["identity"],
            "toolchain/platform/Lake configuration/dependency pin mismatch")
    require(context.search == manifest["search_path"], "ordered search_path differs from snapshot")
    require(set(context.roots) == set(manifest["root_names"]), "root names differ from snapshot")
    for item in manifest.get("external_toolchain_objects", []):
        path = context.libdir / relative(item["path"])
        regular(path)
        require(path.stat().st_size == item["size"] and sha256(path) == item["sha256"],
                f"toolchain import object mismatch: {item['path']}")


def object_diff(context, manifest):
    matching, missing, conflicts = [], [], []
    destinations = set()
    for entry in manifest["entries"]:
        path = context.destination(entry["path"])
        require(path not in destinations, f"root mappings alias the same target file: {path}")
        destinations.add(path)
        if not path.exists():
            missing.append(entry)
        elif path.is_file() and path.stat().st_size == entry["size"] and sha256(path) == entry["sha256"]:
            matching.append(entry)
        else:
            conflicts.append(entry)
    return matching, missing, conflicts


def available_parent(path):
    while not path.exists():
        path = path.parent
    require(path.is_dir(), f"parent is not a directory: {path}")
    return path


def restore(context, bundle, expected_sha=None):
    manifest = load_bundle(bundle, expected_sha)
    compatible(context, manifest)
    matching, missing, conflicts = object_diff(context, manifest)
    require(not conflicts, "existing files differ; no files overwritten: " +
            ", ".join(x["path"] for x in conflicts[:20]))
    if not missing:
        extract_verified(bundle, manifest)
        return {"status": "RESTORED", "installed": 0, "reused": len(matching),
                "files": len(manifest["entries"]), "lean_verified": False, "kernel_verified": False,
                "manifest_sha256": sha256(Path(bundle) / "manifest.json")}
    # All tar members are staged and checked before any target object is installed.
    stage_parent = context.project
    stage_bytes = manifest["total_bytes"]
    requirements = {}
    for path, size in [(stage_parent, stage_bytes)] + [(context.destination(x["path"]).parent, x["size"]) for x in missing]:
        parent = available_parent(path)
        device = parent.stat().st_dev
        prior = requirements.get(device, (parent, 0))
        requirements[device] = (parent, prior[1] + size)
    for parent, size in requirements.values():
        require(shutil.disk_usage(parent).free >= size + BLOCK,
                f"insufficient restore space on {parent}: need {size + BLOCK} bytes")
    stage = Path(tempfile.mkdtemp(prefix=".lean-cache-stage-", dir=stage_parent))
    installed = []
    try:
        extract_verified(bundle, manifest, stage)
        for entry in missing:
            target = context.destination(entry["path"])
            target.parent.mkdir(parents=True, exist_ok=True)
            context.destination(entry["path"])
            if target.exists():
                require(target.is_file() and sha256(target) == entry["sha256"],
                        f"target changed during restore: {entry['path']}")
                continue
            fd, temp_name = tempfile.mkstemp(prefix=".lean-cache-install-", dir=target.parent)
            temp_path = Path(temp_name)
            try:
                with os.fdopen(fd, "wb") as dest, open(stage / entry["path"], "rb") as source:
                    shutil.copyfileobj(source, dest, BLOCK)
                    dest.flush()
                    os.fsync(dest.fileno())
                os.chmod(temp_path, 0o644)
                # Atomic no-clobber publication, including a concurrent builder race.
                try:
                    os.link(temp_path, target)
                    installed.append(entry["path"])
                except FileExistsError:
                    require(target.is_file() and not target.is_symlink() and sha256(target) == entry["sha256"],
                            f"concurrent conflicting target: {entry['path']}")
            finally:
                temp_path.unlink(missing_ok=True)
        _, left, conflict = object_diff(context, manifest)
        require(not left and not conflict, "target verification failed after install")
        return {"status": "RESTORED", "installed": len(installed), "reused": len(matching),
                "files": len(manifest["entries"]), "lean_verified": False, "kernel_verified": False,
                "manifest_sha256": sha256(Path(bundle) / "manifest.json")}
    finally:
        shutil.rmtree(stage, ignore_errors=True)


def verify_target(context, bundle, expected_sha=None, import_check=False, kernel=False, timeout=600):
    manifest = load_bundle(bundle, expected_sha)
    compatible(context, manifest)
    matching, missing, conflicts = object_diff(context, manifest)
    report = {"status": "OBJECTS_VERIFIED" if not missing and not conflicts else "INCOMPLETE",
              "matched": len(matching), "missing": [x["path"] for x in missing],
              "conflicts": [x["path"] for x in conflicts],
              "lean_verified": False, "kernel_verified": False, "checks": [],
              "checked_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
              "manifest_sha256": sha256(Path(bundle) / "manifest.json")}
    if missing or conflicts:
        return report
    for item in manifest.get("modules", []):
        chosen = context.resolve_module(item["module"])
        require(context.encode(chosen) == item["object"], f"module resolution changed: {item['module']}")
    consumers = manifest.get("consumers", [])
    if import_check or kernel:
        require(consumers, "no consumers declared; add modules to config and create a new snapshot")
        for module in consumers:
            validate_module(module)
        output = run([context.lean, "--stdin"], cwd=context.project, env=context.env,
                     input_text="".join(f"import {m}\n" for m in consumers), timeout=timeout)
        report.update(status="IMPORT_VERIFIED", lean_verified=True)
        report["checks"].append({"kind": "lean_import", "exit_code": 0, "output": output,
                                 "command": [context.lean, "--stdin"],
                                 "consumers": consumers})
    if kernel:
        checker = context.config.get("leanchecker") or str(Path(context.lean).with_name("leanchecker"))
        if not Path(checker).is_file():
            checker = str(context.libdir.parent.parent / "bin" / "leanchecker")
        require(Path(checker).is_file(), f"independent leanchecker unavailable: {checker}")
        checker_sha256 = sha256(checker)
        for module in consumers:
            output = run([checker, module], cwd=context.project, env=context.env, timeout=timeout)
            report["checks"].append({"kind": "leanchecker", "module": module,
                                     "exit_code": 0, "output": output,
                                     "command": [checker, module], "checker_sha256": checker_sha256})
        report.update(status="KERNEL_RECHECKED", kernel_verified=True)
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command", required=True)
    for name in ("backup", "restore", "verify"):
        sub = subs.add_parser(name)
        sub.add_argument("--config", required=True)
        sub.add_argument("--project", default=".")
        sub.add_argument("--lean")
        sub.add_argument("--report")
        if name == "backup":
            sub.add_argument("--output", required=True)
            sub.add_argument("--chunk-mib", type=int, default=256)
        else:
            sub.add_argument("--bundle", required=True)
            sub.add_argument("--manifest-sha256")
        if name == "verify":
            sub.add_argument("--import-check", action="store_true")
            sub.add_argument("--kernel", action="store_true")
            sub.add_argument("--timeout", type=int, default=600)
    inspect = subs.add_parser("inspect")
    inspect.add_argument("--bundle", required=True)
    inspect.add_argument("--manifest-sha256")
    inspect.add_argument("--report")
    args = parser.parse_args(argv)
    try:
        destination_report = report_path(args.report) if args.report else None
        if args.command == "inspect":
            manifest = verify_archive(args.bundle, args.manifest_sha256)
            result = {"status": "ARCHIVE_VERIFIED", "files": len(manifest["entries"]),
                      "bytes": manifest["total_bytes"], "scope": manifest["scope"],
                      "consumers": manifest["consumers"], "lean_verified": False, "kernel_verified": False}
        else:
            context = Context(read_json(args.config), args.project, args.lean)
            if args.command == "backup":
                result = backup(context, args.output, args.chunk_mib * BLOCK)
            elif args.command == "restore":
                result = restore(context, args.bundle, args.manifest_sha256)
            else:
                result = verify_target(context, args.bundle, args.manifest_sha256,
                                       args.import_check, args.kernel, args.timeout)
        if destination_report:
            report_path(destination_report)
            with open(destination_report, "x", encoding="utf-8") as stream:
                stream.write(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 1 if result["status"] == "INCOMPLETE" else 0
    except (CacheError, OSError, ValueError, KeyError, TypeError, tarfile.TarError,
            subprocess.TimeoutExpired) as error:
        print(json.dumps({"status": "FAILED", "error": str(error),
                          "lean_verified": False, "kernel_verified": False}, ensure_ascii=False), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
