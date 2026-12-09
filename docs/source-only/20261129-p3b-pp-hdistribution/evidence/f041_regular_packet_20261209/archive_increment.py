"""Archive the two accepted B regular-packet modules, then restore them.

Usage: python3 archive_increment.py ACCEPTED_WORKSPACE
One source is new production and one is a private acceptance application.
All existing dependencies are reused from the accepted cache without rebuilds.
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
    "ImbalancedChen.Part3ActualRegularPacketAssembly",
    "RegularPacketApplicationCheck",
]
roles = ["new_production", "new_private_acceptance_only"]
role_counts = {
    "new_production": 1,
    "new_private_acceptance_only": 1,
}

def read_json(rel):
    return json.loads((w / rel).read_text())

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

compiled = {r["module"]: r for r in read_json("compile-records.json")}
kernels = {r["module"]: r for r in read_json("kernel-records.json")}
assert set(compiled) == set(kernels) == set(modules)
closure = read_json("src/regular-packet-closure.json")
assert not closure["unresolved"]
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert read_json("audit-record.json")["exit_code"] == 0
assert read_json("audit-record.json")["audit_source_sha256"] == sha((w / "src/AuditRegularPacket.lean").read_bytes())
assert read_json("ROOT_CONSUMPTION.json")["all_required_roots_consumed"]
setup = read_json("setup-record.json")
assert setup["baseline_commit"] == "235fefcc2d50d7fd536f92e18cf7e179d010798d"
assert Path(setup["base"]).resolve() == w
parent = Path(setup["parent"])
assert str(parent) == "/workspace/b-f041-holomorphic-trace-20261209-r1"
parent_path_file = parent / "lean-path.txt"
# The coordinator measures this exact file and supplies the setup field before
# packaging. A missing value is a failure, never a guessed parent-cache binding.
parent_path_sha256 = setup["parent_lean_path_sha256"]
assert parent_path_sha256 == "0ac1746fef86b2259d6f26418f06e4156ac8b7437235706b3b556ff11e58708c"
assert len(parent_path_sha256) == 64
assert all(c in "0123456789abcdef" for c in parent_path_sha256)
assert sha(parent_path_file.read_bytes()) == parent_path_sha256
manifest = {
    "base_commit": setup["baseline_commit"],
    "branch": "codex/line-b-m001-actual-s1-20261201",
    "scope": "Original regular packet assembly: uniform divisor loss, canonical H packet plus retained Maass packet on the original positive discrete measure, followed by accepted continuous packet; original raw H classical applicability and Maass input remain explicit; actual private application constructs the unchanged ClassicalInputs and consumes original F041; complete actual S03, F041/F043/hUpper/S1 remain open",
    "toolchain": {
        "lean": "4.33.0-rc1",
        "lean_commit": "62eed1db4d67327ec8120be05f1a1b0847d74561",
        "mathlib_commit": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
    },
    "original_object_directory": str(w / "lib"),
    "role_counts": role_counts,
    "restoration_is_new_mathematics": False,
    "selected_restoration_object_count": 0,
    "old_dependency_rebuild_count": 0,
    "parent_cache_objects_included": False,
    "unchanged_import_source_bindings": "REUSE_SOURCE_BINDINGS.json",
    "terminal_delta_receipt": "TERMINAL_DELTA.json",
    "parent_cache": {
        "parent_base": str(parent),
        "lean_path_sha256": parent_path_sha256,
        "accepted_commit": "235fefcc2d50d7fd536f92e18cf7e179d010798d",
        "accepted_increment": "f041-holomorphic-trace-20261209.zip",
        "accepted_increment_sha256": "5f92de94b0949846668909fde4dcd880b23cb6c11ce55e0238f398531b5f1de9",
        "cache_objects_copied": False,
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
    assert "-DElab.async=false" in compiled[module]["command"]
    assert "-DwarningAsError=true" in compiled[module]["command"]
    command = compiled[module]["command"]
    assert Path(command[command.index("-o") + 1]) == w / "lib" / (rel + ".olean")
    assert Path(command[command.index("-i") + 1]) == w / "lib" / (rel + ".ilean")
    assert module in kernels[module]["command"]
    assert any(Path(x).name == "leanchecker" for x in kernels[module]["command"])
    assert kernels[module]["source_sha256"] == sha(raw)
    assert kernels[module]["object_sha256"] == compiled[module]["object_sha256"]
    item = {
        "module": module, "role": role,
        "strict_compile_record_verified": True,
        "fresh_strict_compilation_this_resume": module == "RegularPacketApplicationCheck",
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

required = [
    "src/AuditRegularPacket.lean", "src/RestoreCheck.lean",
    "src/regular-packet-closure.json", "src/regular-packet-project-edges.json",
    "src/regular-packet-module-declarations.json",
    "compile-records.json", "kernel-records.json", "audit-record.json",
    "setup-record.json", "ROOT_CONSUMPTION.json", "REUSE_SOURCE_BINDINGS.json",
    "TERMINAL_DELTA.json", "reuse-source-metadata.json", "MANUSCRIPT_SOURCE.json",
    "ADMISSION.md", "ADMISSION_REVIEW.md", "MATHEMATICAL_REVIEW.md",
    "README.md", "RESTORE.md", "archive_increment.py", "restore_increment.py",
    "lean-path.txt", "compile_selected.py", "validate_increment.py", "build_consumption.py",
]
for rel in required:
    path = w / rel
    assert path.is_file(), rel
    paths.add(path)
restore_imports = {
    word for line in (w / "src/RestoreCheck.lean").read_text().splitlines()
    if line.startswith("import ") for word in line.split()[1:]
}
assert set(modules) <= restore_imports
# Include bounded preparation/review receipts and diagnostics, but never the
# parent cache or stale generated archive/restore summaries.
excluded = {"source-object-manifest.json", "archive-summary.json", "restore-record.json"}
for path in w.iterdir():
    if path.is_file() and path.suffix in {".py", ".md", ".json", ".txt"} and path.name not in excluded:
        paths.add(path)
paths.update(p for p in (w / "logs").rglob("*") if p.is_file())
for path in (w / "src").glob("*.lean"):
    paths.add(path)
object_paths = {str(p.relative_to(w)) for p in paths if p.suffix in {".olean", ".ilean"}}
expected_objects = {"lib/" + m.replace(".", "/") + "." + s for m in modules for s in ["olean", "ilean"]}
assert object_paths == expected_objects and len(object_paths) == 4
paths = sorted(paths)
for path in paths:
    assert not path.is_symlink()
    raw = path.read_bytes()
    manifest["payload"][str(path.relative_to(w))] = {"sha256": sha(raw), "size": len(raw)}
manifest_path = w / "source-object-manifest.json"
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
paths.append(manifest_path)
archive = w / "f041-regular-packet-20261209.zip"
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
    "payload_count": len(paths), "source_module_count": 2, "strict_module_count": 2,
    "strict_object_count": 4, "object_count": 4,
    "role_counts": role_counts,
    "restoration_is_new_mathematics": False,
    "selected_restoration_object_count": 0,
    "old_dependency_rebuild_count": 0,
    "cached_imports_rebuilt": False,
    "parent_cache_objects_included": False, "zip_integrity": "PASS",
    "all_payload_hashes": "PASS", "restore_import_exit_code": restore["exit_code"],
    "restored_path": str(restored), "restore_elapsed_seconds": restore["elapsed_seconds"],
    "unchanged_import_aliases": restore["unchanged_import_aliases"],
    "release_uploaded": False, "source_object_manifest": str(manifest_path),
    "closure": {k: v for k, v in closure.items() if k != "project_modules"},
    "project_module_count": len(closure["project_modules"]),
}
(w / "archive-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary), flush=True)
