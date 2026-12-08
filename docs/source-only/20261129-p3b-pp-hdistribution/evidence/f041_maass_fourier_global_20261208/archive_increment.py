"""Archive the accepted B Maass Fourier increment and its necessary restored objects.

Usage: python3 archive_increment.py ACCEPTED_WORKSPACE
The workspace must contain final strict-build, independent-kernel, and closure
receipts. Only the 18 listed dependency modules and two new target modules are
packaged. The unchanged ancestor cache is neither copied nor rebuilt.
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
PRODUCTION = "ImbalancedChen.Part3ActualImaginaryMaassFourierGlobal"
APPLICATION = "MaassFourierBasisApplicationCheck"
REPAIRED = {
    "ImbalancedChen.Part3ActualGeneralKRightEndpoint",
    "ImbalancedChen.Part3ActualImaginaryKNonzero",
}
ROLE_COUNTS = {
    "new_production": 1,
    "new_private_acceptance_only": 1,
    "compatibility_repair": 2,
    "restored_unchanged": 16,
}


def read_json(rel):
    return json.loads((w / rel).read_text())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def unique_records(rel):
    records = read_json(rel)
    assert isinstance(records, list), rel
    result = {record["module"]: record for record in records}
    assert len(result) == len(records), f"Duplicate final records in {rel}"
    return result


def role(module):
    if module == PRODUCTION:
        return "new_production"
    if module == APPLICATION:
        return "new_private_acceptance_only"
    if module in REPAIRED:
        return "compatibility_repair"
    return "restored_unchanged"


dependencies = read_json("dependency-build-order.json")
assert isinstance(dependencies, list) and all(isinstance(m, str) for m in dependencies)
assert len(dependencies) == len(set(dependencies)) == 18
assert REPAIRED <= set(dependencies)
assert PRODUCTION not in dependencies and APPLICATION not in dependencies
modules = dependencies + [PRODUCTION, APPLICATION]
compiled = unique_records("compile-records.json")
kernels = unique_records("kernel-records.json")
assert set(modules) <= compiled.keys() and set(modules) <= kernels.keys()
closure = read_json("src/maass-global-closure.json")
assert not closure["unresolved"]
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
if (w / "maass-global-closure.json").is_file():
    assert closure == read_json("maass-global-closure.json")
assert read_json("audit-record.json")["exit_code"] == 0
assert read_json("ROOT_CONSUMPTION.json")["all_required_roots_consumed"]
setup = read_json("setup-record.json")
parent_base = Path(setup["parent_base"])
parent_path_file = parent_base / "lean-path.txt"
assert parent_path_file.is_file()
parent_path_sha = sha(parent_path_file.read_bytes())
if "parent_path_sha256" in setup:
    assert setup["parent_path_sha256"] == parent_path_sha

manifest = {
    "base_commit": "f279e1c85229a0104da877ee335d61bc60ce913e",
    "branch": "codex/line-b-m001-actual-s1-20261201",
    "scope": "S1 b=3/4; same-representative global Maass Fourier row and original B15 application only; ClassicalInputs/F041/F043/hUpper/S1 remain open",
    "toolchain": {
        "lean": "4.33.0-rc1",
        "lean_commit": "62eed1db4d67327ec8120be05f1a1b0847d74561",
        "mathlib_commit": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
        "goldbach_base_commit": "09b97db5764ade1246bfb77206baa1b124760958",
    },
    "observed_toolchain": setup.get("toolchain"),
    "original_object_directory": str(w / "lib"),
    "role_counts": ROLE_COUNTS,
    "restoration_is_new_mathematics": False,
    "compatibility_repairs_are_new_mathematics": False,
    "unchanged_import_source_bindings": "REUSE_SOURCE_BINDINGS.json",
    "parent_cache": {
        "parent_base": str(parent_base),
        "lean_path_sha256": parent_path_sha,
        "accepted_increment": "f043-conductor-loghalf-20261208.zip",
        "accepted_commit": "f279e1c85229a0104da877ee335d61bc60ce913e",
        "ancestor_objects_included": False,
    },
    "modules": [],
    "closure": closure,
    "payload": {},
}
paths = set()
for module in modules:
    source = w / "src" / (module.replace(".", "/") + ".lean")
    raw = source.read_bytes()
    assert sha(raw) == compiled[module]["source_sha256"], module
    assert compiled[module]["exit_code"] == kernels[module]["exit_code"] == 0, module
    entry = {
        "module": module,
        "source": str(source.relative_to(w)),
        "source_sha256": sha(raw),
        "source_bytes": len(raw),
        "source_git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "role": role(module),
        "compile_record": compiled[module],
        "kernel_record": kernels[module],
        "objects": [],
    }
    paths.add(source)
    for suffix in ("olean", "ilean"):
        obj = w / "lib" / (module.replace(".", "/") + "." + suffix)
        assert obj.is_file() and not obj.is_symlink(), obj
        data = obj.read_bytes()
        digest = sha(data)
        if suffix == "olean":
            assert digest == compiled[module]["object_sha256"], module
        entry["objects"].append({
            "file": str(obj.relative_to(w)), "sha256": digest, "size": len(data)
        })
        paths.add(obj)
    manifest["modules"].append(entry)
assert len(manifest["modules"]) == 20
assert sum(len(m["objects"]) for m in manifest["modules"]) == 40
assert {r: sum(m["role"] == r for m in manifest["modules"]) for r in ROLE_COUNTS} == ROLE_COUNTS

# The final acceptance receipts and restore entry point are mandatory. Other
# workspace evidence JSON files include failed attempts without promoting them
# to accepted module receipts. Archive/restore output records are generated later.
for rel in (
    "src/AuditMaassFourierGlobal.lean", "src/RestoreCheck.lean",
    "src/maass-global-closure.json", "src/maass-global-project-edges.json",
    "dependency-build-order.json", "compile-records.json", "kernel-records.json",
    "audit-record.json", "setup-record.json", "ROOT_CONSUMPTION.json",
    "REUSE_ADMISSION.json", "REUSE_SOURCE_BINDINGS.json",
    "archive_increment.py", "restore_increment.py", "RESTORE.md", "lean-path.txt",
):
    path = w / rel
    assert path.is_file(), path
    paths.add(path)
excluded_json = {"source-object-manifest.json", "archive-summary.json", "restore-record.json"}
paths.update(p for p in w.glob("*.json") if p.name not in excluded_json)
paths.update(p for p in (w / "logs").rglob("*") if p.is_file())
if (w / "README.md").is_file():
    paths.add(w / "README.md")
paths = sorted(paths)
for path in paths:
    assert path.is_file() and not path.is_symlink(), path
    raw = path.read_bytes()
    manifest["payload"][str(path.relative_to(w))] = {"sha256": sha(raw), "size": len(raw)}
manifest_path = w / "source-object-manifest.json"
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
paths.append(manifest_path)
archive = w / "f041-maass-fourier-global-20261208.zip"
with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as bundle:
    for path in paths:
        bundle.write(path, str(path.relative_to(w)))
restored = Path(tempfile.mkdtemp(prefix="restore-", dir=w)) / "extracted"
run = subprocess.run([
    sys.executable, str(w / "restore_increment.py"), str(archive),
    str(restored), str(parent_path_file)
], check=False)
if run.returncode:
    raise SystemExit(run.returncode)
record = json.loads((restored / "restore-record.json").read_text())
shutil.copyfile(restored / "restore-import.log", w / "restore-import.log")
shutil.copyfile(restored / "restore-record.json", w / "restore-record.json")
raw = archive.read_bytes()
summary = {
    "archive_path": str(archive),
    "archive_sha256": sha(raw),
    "archive_bytes": len(raw),
    "payload_count": len(paths),
    "source_module_count": 20,
    "object_count": 40,
    "role_counts": ROLE_COUNTS,
    "new_production_module_count": 1,
    "new_private_acceptance_module_count": 1,
    "compatibility_repair_module_count": 2,
    "restored_unchanged_module_count": 16,
    "restoration_is_new_mathematics": False,
    "ancestor_objects_included": False,
    "zip_integrity": "PASS",
    "all_payload_hashes": "PASS",
    "restore_import_exit_code": record["exit_code"],
    "restored_path": str(restored),
    "restore_elapsed_seconds": record["elapsed_seconds"],
    "unchanged_import_aliases": record["unchanged_import_aliases"],
    "release_uploaded": False,
    "source_object_manifest": str(manifest_path),
    "closure": {k: v for k, v in closure.items() if k != "project_modules"},
    "project_module_count": len(closure["project_modules"]),
}
(w / "archive-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary), flush=True)
