"""Package only B12's real new objects, then verify an isolated extraction.

Usage: python3 archive_increment.py ORIGINAL_B12_WORKSPACE
No existing Lean cache is changed or rebuilt.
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
read_json = lambda rel: json.loads((w / rel).read_text())
sha = lambda raw: hashlib.sha256(raw).hexdigest()
plan = read_json("module-plan.json")
compiled = {v["module"]: v for n in (2, 3)
            for v in read_json(f"compile-records-{n}.json")}
kernels = {v["module"]: v for v in read_json("kernel-records.json")}
closure = read_json("src/conductor-band-closure.json")
assert closure == read_json("conductor-band-closure.json")
assert closure["visited"] == 97347 and not closure["unresolved"]
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert len(read_json("accepted-object-matches.json")) == 40
manifest = {
    "base_commit": "ead08c28c185b084dcbcfd9cca98b75ddb857b42",
    "branch": "codex/line-b-m001-actual-s1-20261201",
    "scope": "S1 b=3/4, original actual conductor band only; complete F043/hAbove/hUpper/S1 OPEN",
    "toolchain": {
        "lean": "4.33.0-rc1", "lean_commit": "62eed1db4d67327ec8120be05f1a1b0847d74561",
        "mathlib_commit": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
        "goldbach_base_commit": "09b97db5764ade1246bfb77206baa1b124760958",
    },
    "accepted_import_objects_matched": 40,
    "unchanged_import_source_bindings": "REUSE_SOURCE_BINDINGS.json",
    "parent_increments": [
        {"name": "f043-high-conductor-subhalf-20261207.zip",
         "sha256": "f413633e649b0345295f7dcc9d3a8dba8c2acf3e822f4fac5b490e5a706fe752"},
        {"name": "f045-tagged-above-upper-20261207.zip",
         "sha256": "f0433ae678135c68248706eda287ce1d539ef5be786d65e9b28175b0dd2991fe"},
    ],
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
assert len(manifest["modules"]) == 4
assert sum(len(x["objects"]) for x in manifest["modules"]) == 8
for rel in (
    "src/AuditConductorBand.lean", "src/RestoreCheck.lean",
    "src/conductor-band-closure.json", "src/conductor-band-project-edges.json",
    "module-plan.json", "validate_targets.py", "archive_increment.py", "restore_increment.py",
    "RESTORE.md", "lean-path.txt", "setup-record.json", "import-layout.json",
    "accepted-object-matches.json", "REUSE_ADMISSION.json", "REUSE_SOURCE_BINDINGS.json",
    "ROOT_CONSUMPTION.json", "RUN_RECEIPTS.json", "TERMINAL_DELTA.json", "source-screen.json",
    "conductor-band-closure.json", "compile-records-1.json", "compile-records-2.json",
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
archive = w / "f043-conductor-band-20261208.zip"
with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as bundle:
    for path in paths:
        bundle.write(path, str(path.relative_to(w)))
assert archive.stat().st_size <= 8 * 1024 * 1024, "Do not exceed export retention"

restore_parent = Path(tempfile.mkdtemp(prefix="restore-", dir=w))
restored = restore_parent / "extracted"
old_path_file = read_json("setup-record.json")["old_path_file"]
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
    "payload_count": len(paths), "production_module_count": 3,
    "acceptance_module_count": 1, "source_module_count": 4, "object_count": 8,
    "zip_integrity": "PASS", "all_payload_hashes": "PASS",
    "restore_import_exit_code": record["exit_code"], "restored_path": str(restored),
    "restore_elapsed_seconds": record["elapsed_seconds"],
    "unchanged_import_aliases": record["unchanged_import_aliases"],
    "release_uploaded": False,
    "source_object_manifest": str(manifest_path),
    "closure": {k: v for k, v in closure.items() if k != "project_modules"},
    "project_module_count": len(closure["project_modules"]),
}
(w / "archive-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary), flush=True)
