"""Package only the two new B14 modules and their four real proof objects.

Usage: python3 archive_increment.py ACCEPTED_WORKSPACE
Requires the completed strict, independent kernel and type/value receipts.
The unchanged B12 dependency cache is neither copied nor rebuilt.
"""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

w = Path(sys.argv[1]).resolve()


def read_json(rel):
    return json.loads((w / rel).read_text().rstrip("\\n"))


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


plan = read_json("module-plan.json")
compiled = {r["module"]: r for r in read_json("compile-records-3.json")}
kernels = {r["module"]: r for r in read_json("kernel-records.json")}
closure = read_json("src/loghalf-closure.json")
assert closure == read_json("loghalf-closure.json")
assert not closure["unresolved"]
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert read_json("audit-record.json")["exit_code"] == 0
assert read_json("ROOT_CONSUMPTION.json")["all_required_roots_consumed"]
setup = read_json("setup-record.json")
assert len(setup["parent_objects"]) == 8
manifest = {
    "base_commit": "b7d14018dc10de5f8937a43a84f0e6294fe1a0ce",
    "branch": "codex/line-b-m001-actual-s1-20261201",
    "scope": "S1 b=3/4; original Above(D,D)-Above(H,D) only; F043/hAbove/hUpper/S1 OPEN",
    "toolchain": {
        "lean": "4.33.0-rc1",
        "lean_commit": "62eed1db4d67327ec8120be05f1a1b0847d74561",
        "mathlib_commit": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
        "goldbach_base_commit": "09b97db5764ade1246bfb77206baa1b124760958",
    },
    "accepted_parent_objects_matched": 8,
    "unchanged_import_source_bindings": "REUSE_SOURCE_BINDINGS.json",
    "parent_increments": [{
        "name": "f043-conductor-band-20261208.zip",
        "sha256": "953908bc1412ac324249f312595581c8f3f666b8073430ac286b51e136974ae3",
        "commit": "d0964ea5dc07684bd2ae15194871349550cdb06b",
    }],
    "modules": [], "closure": closure, "payload": {},
}
paths = []
for spec in plan:
    module = spec["module"]
    source = w / "src" / spec["path"]
    raw = source.read_bytes()
    assert sha(raw) == spec["sha256"] == compiled[module]["source_sha256"]
    assert compiled[module]["exit_code"] == kernels[module]["exit_code"] == 0
    entry = {
        "module": module, "source": str(source.relative_to(w)),
        "source_sha256": sha(raw), "source_bytes": len(raw),
        "source_git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "role": "production" if module.startswith("ImbalancedChen.") else "private_acceptance_only",
        "compile_record": compiled[module], "kernel_record": kernels[module], "objects": [],
    }
    paths.append(source)
    for suffix in ("olean", "ilean"):
        obj = w / "lib" / (module.replace(".", "/") + "." + suffix)
        assert obj.is_file() and not obj.is_symlink()
        data = obj.read_bytes()
        entry["objects"].append({"file": str(obj.relative_to(w)), "sha256": sha(data), "size": len(data)})
        paths.append(obj)
    manifest["modules"].append(entry)
assert len(manifest["modules"]) == 2
assert sum(len(m["objects"]) for m in manifest["modules"]) == 4
for rel in (
    "src/AuditConductorLogHalf.lean", "src/RestoreCheck.lean",
    "src/loghalf-closure.json", "src/loghalf-project-edges.json",
    "module-plan.json", "archive_increment.py", "restore_increment.py",
    "RESTORE.md", "lean-path.txt", "setup-record.json",
    "REUSE_ADMISSION.json", "REUSE_SOURCE_BINDINGS.json", "ROOT_CONSUMPTION.json",
    "RUN_RECEIPTS.json", "TERMINAL_DELTA.json", "source-screen.json",
    "loghalf-closure.json", "compile-records-1.json", "compile-records-2.json",
    "compile-records-3.json", "kernel-records.json", "audit-record.json",
):
    paths.append(w / rel)
paths.extend(sorted((w / "logs").glob("*.log")))
assert len(paths) == len(set(paths))
for path in paths:
    assert path.is_file() and not path.is_symlink(), path
    raw = path.read_bytes()
    manifest["payload"][str(path.relative_to(w))] = {"sha256": sha(raw), "size": len(raw)}
manifest_path = w / "source-object-manifest.json"
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
paths.append(manifest_path)
archive = w / "f043-conductor-loghalf-20261208.zip"
with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as bundle:
    for path in paths:
        bundle.write(path, str(path.relative_to(w)))
assert archive.stat().st_size <= 8 * 1024 * 1024
restored = Path(tempfile.mkdtemp(prefix="restore-", dir=w)) / "extracted"
old_path_file = str(Path(setup["parent_base"]) / "lean-path.txt")
run = subprocess.run([sys.executable, str(w / "restore_increment.py"), str(archive),
                      str(restored), old_path_file], check=False)
if run.returncode:
    raise SystemExit(run.returncode)
record = json.loads((restored / "restore-record.json").read_text())
shutil.copyfile(restored / "restore-import.log", w / "restore-import.log")
shutil.copyfile(restored / "restore-record.json", w / "restore-record.json")
raw = archive.read_bytes()
summary = {
    "archive_path": str(archive), "archive_sha256": sha(raw), "archive_bytes": len(raw),
    "payload_count": len(paths), "production_module_count": 1,
    "acceptance_module_count": 1, "source_module_count": 2, "object_count": 4,
    "zip_integrity": "PASS", "all_payload_hashes": "PASS",
    "restore_import_exit_code": record["exit_code"], "restored_path": str(restored),
    "restore_elapsed_seconds": record["elapsed_seconds"],
    "unchanged_import_aliases": record["unchanged_import_aliases"],
    "release_uploaded": False, "source_object_manifest": str(manifest_path),
    "closure": {k: v for k, v in closure.items() if k != "project_modules"},
    "project_module_count": len(closure["project_modules"]),
}
(w / "archive-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary), flush=True)
