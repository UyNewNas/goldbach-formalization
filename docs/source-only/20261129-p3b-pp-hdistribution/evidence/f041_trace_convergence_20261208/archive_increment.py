"""Archive the two accepted B trace-convergence modules, then restore them.

Usage: python3 archive_increment.py ACCEPTED_WORKSPACE
Unchanged dependencies are reused from the accepted parent cache, not copied.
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
modules = [
    "ImbalancedChen.P3BM001ActualSquareE2W4TraceConvergence",
    "TraceConvergenceApplicationCheck",
]
roles = ["new_production", "new_private_acceptance_only"]
role_counts = {r: 1 for r in roles}

def read_json(rel):
    return json.loads((w / rel).read_text())

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

compiled = {r["module"]: r for r in read_json("compile-records.json")}
kernels = {r["module"]: r for r in read_json("kernel-records.json")}
assert set(compiled) == set(kernels) == set(modules)
closure = read_json("src/trace-convergence-closure.json")
assert not closure["unresolved"]
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert read_json("audit-record.json")["exit_code"] == 0
assert read_json("ROOT_CONSUMPTION.json")["all_required_roots_consumed"]
setup = read_json("setup-record.json")
parent = Path(setup["parent_base"])
parent_path_file = parent / "lean-path.txt"
assert sha(parent_path_file.read_bytes()) == setup["parent_path_sha256"]

manifest = {
    "base_commit": setup["base_commit"],
    "branch": "codex/line-b-m001-actual-s1-20261201",
    "scope": "Original sourceTrace convergence from original S05/S08 fields; same original F041 consumer; no complete F041/F043/hUpper/S1 closure",
    "toolchain": {
        "lean": "4.33.0-rc1",
        "lean_commit": "62eed1db4d67327ec8120be05f1a1b0847d74561",
        "mathlib_commit": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
    },
    "original_object_directory": str(w / "lib"),
    "role_counts": role_counts,
    "unchanged_import_source_bindings": "REUSE_SOURCE_BINDINGS.json",
    "parent_cache": {
        "parent_base": str(parent),
        "lean_path_sha256": setup["parent_path_sha256"],
        "accepted_commit": setup["base_commit"],
        "accepted_increment": "f041-maass-fourier-global-20261208.zip",
        "accepted_increment_sha256": "a449b83e022d134457dd374042bf38e5cdbdbcc577dcd2ad1b6705fe62453681",
        "ancestor_objects_included": False,
    },
    "modules": [],
    "closure": closure,
    "payload": {},
}
paths = set()
for module, role in zip(modules, roles):
    rel = module.replace(".", "/")
    source = w / "src" / (rel + ".lean")
    raw = source.read_bytes()
    assert sha(raw) == compiled[module]["source_sha256"]
    assert compiled[module]["exit_code"] == kernels[module]["exit_code"] == 0
    item = {
        "module": module, "role": role,
        "source": str(source.relative_to(w)),
        "source_sha256": sha(raw), "source_bytes": len(raw),
        "source_git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "compile_record": compiled[module], "kernel_record": kernels[module],
        "objects": [],
    }
    paths.add(source)
    for suffix in ["olean", "ilean"]:
        obj = w / "lib" / (rel + "." + suffix)
        assert obj.is_file() and not obj.is_symlink()
        data = obj.read_bytes()
        if suffix == "olean":
            assert sha(data) == compiled[module]["object_sha256"]
        item["objects"].append({"file": str(obj.relative_to(w)), "sha256": sha(data), "size": len(data)})
        paths.add(obj)
    manifest["modules"].append(item)

for rel in [
    "src/AuditTraceConvergence.lean", "src/RestoreCheck.lean",
    "src/trace-convergence-closure.json", "src/trace-convergence-project-edges.json",
    "compile-records.json", "kernel-records.json", "audit-record.json",
    "setup-record.json", "ROOT_CONSUMPTION.json", "REUSE_SOURCE_BINDINGS.json",
    "ADMISSION.md", "MATHEMATICAL_REVIEW.md", "README.md", "RESTORE.md",
    "archive_increment.py", "restore_increment.py", "lean-path.txt",
    "candidate-probe1.json", "candidate-probe2.json", "production-attempt1.json",
    "application-attempt2.json",
]:
    path = w / rel
    assert path.is_file(), rel
    paths.add(path)
paths.update(p for p in (w / "logs").rglob("*") if p.is_file())
paths = sorted(paths)
for path in paths:
    assert not path.is_symlink()
    raw = path.read_bytes()
    manifest["payload"][str(path.relative_to(w))] = {"sha256": sha(raw), "size": len(raw)}
manifest_path = w / "source-object-manifest.json"
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
paths.append(manifest_path)
archive = w / "f041-trace-convergence-20261208.zip"
with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as bundle:
    for path in paths:
        bundle.write(path, str(path.relative_to(w)))
restored = Path(tempfile.mkdtemp(prefix="restore-", dir=w)) / "extracted"
run = subprocess.run([sys.executable, str(w / "restore_increment.py"), str(archive),
                      str(restored), str(parent_path_file)], check=False)
assert run.returncode == 0
restore = json.loads((restored / "restore-record.json").read_text())
for rel in ["restore-import.log", "restore-record.json"]:
    shutil.copyfile(restored / rel, w / rel)
raw = archive.read_bytes()
summary = {
    "archive_path": str(archive), "archive_sha256": sha(raw), "archive_bytes": len(raw),
    "payload_count": len(paths), "source_module_count": 2, "object_count": 4,
    "role_counts": role_counts, "unchanged_imports_rebuilt": False,
    "ancestor_objects_included": False, "zip_integrity": "PASS",
    "all_payload_hashes": "PASS", "restore_import_exit_code": restore["exit_code"],
    "restored_path": str(restored), "restore_elapsed_seconds": restore["elapsed_seconds"],
    "unchanged_import_aliases": restore["unchanged_import_aliases"],
    "release_uploaded": False, "source_object_manifest": str(manifest_path),
    "closure": {k: v for k, v in closure.items() if k != "project_modules"},
    "project_module_count": len(closure["project_modules"]),
}
(w / "archive-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary), flush=True)
