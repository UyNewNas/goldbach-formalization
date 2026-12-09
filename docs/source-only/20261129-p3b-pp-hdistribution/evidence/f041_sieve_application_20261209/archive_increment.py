"""Archive the three accepted B S05 application modules, then restore them.

Usage: python3 archive_increment.py ACCEPTED_WORKSPACE
Two sources are new production and one is a private acceptance application.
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

if len(sys.argv) != 2:
    raise SystemExit("Usage: archive_increment.py ACCEPTED_WORKSPACE")
w = Path(sys.argv[1]).resolve()
modules = [
    "ImbalancedChen.Part3ActualContinuousCoefficientMeasurable",
    "ImbalancedChen.Part3ActualRegularSieveApplication",
    "SieveApplicationCheck",
]
roles = ["new_production", "new_production", "new_private_acceptance_only"]
role_counts = {
    "new_production": 2,
    "new_private_acceptance_only": 1,
}

def read_json(rel):
    return json.loads((w / rel).read_text())

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

strict_records = read_json("compile-records.json")
kernel_records = read_json("kernel-records.json")
assert [r["module"] for r in strict_records] == modules
assert [r["module"] for r in kernel_records] == modules
compiled = {r["module"]: r for r in strict_records}
kernels = {r["module"]: r for r in kernel_records}
assert set(compiled) == set(kernels) == set(modules)
closure = read_json("src/sieve-application-closure.json")
assert not closure["unresolved"]
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert read_json("audit-record.json")["exit_code"] == 0
assert read_json("audit-record.json")["audit_source_sha256"] == sha((w / "src/AuditSieveApplication.lean").read_bytes())
audit = read_json("audit-record.json")
assert audit["closure_sha256"] == sha((w / "src/sieve-application-closure.json").read_bytes())
assert audit["project_edges_sha256"] == sha((w / "src/sieve-application-project-edges.json").read_bytes())
assert audit["lean_path_sha256"] == sha((w / "lean-path.txt").read_bytes())
consumption = read_json("ROOT_CONSUMPTION.json")
assert consumption["all_required_roots_consumed"] is True
assert consumption["transitive_type_and_value_closure"] == closure
assert consumption["conditional_original_S05_application_verified"] is True
assert consumption["actual_spectral_family_constructed"] is False
assert consumption["complete_S05_regularSieve_closed"] is False
assert consumption["full_F041_F043_hUpper_S1_closures_added"] == 0
assert closure["direct_root_count"] == 6
assert len(consumption["actual_value_paths"]) == 17
assert len(consumption["required_ordered_value_paths"]) == 11
assert consumption["execution_records"] == {
    "compile_records": strict_records, "kernel_records": kernel_records, "audit_record": audit,
}
reuse = read_json("reuse-source-metadata.json")
assert len(reuse) == len({r["module"] for r in reuse}) == 13
assert read_json("metadata-provenance.json")["metadata_sha256"] == sha((w / "reuse-source-metadata.json").read_bytes())
assert read_json("REUSE_SOURCE_BINDINGS.json")["all_expected_object_hashes_match"] is True
setup = read_json("setup-record.json")
assert setup["baseline_commit"] == "80cf34446ed27ec335fb2ff7cf6e9a2370b5ea3e"
assert Path(setup["base"]).resolve() == w
parent = Path(setup["parent"])
assert str(parent) == "/workspace/b-f041-regular-packet-20261209-r1"
parent_path_file = parent / "lean-path.txt"
# The coordinator measures this exact file and supplies the setup field before
# packaging. A missing value is a failure, never a guessed parent-cache binding.
parent_path_sha256 = setup["parent_lean_path_sha256"]
assert parent_path_sha256 == "e923e6ebf96526e5d9f8157c7e48e83a10d2e1a6cc201a39ba6024dc97efd80b"
assert len(parent_path_sha256) == 64
assert all(c in "0123456789abcdef" for c in parent_path_sha256)
assert sha(parent_path_file.read_bytes()) == parent_path_sha256
manifest = {
    "base_commit": setup["baseline_commit"],
    "branch": "codex/line-b-m001-actual-s1-20261201",
    "scope": "Conditional application of registered original three-component S05 bounds to the unchanged regularSieve field: actual continuous coefficient measurability, signed native/printed energy normalization, original cut measure decomposition, finite local L2 and uniform scalar budget; original external spectral bounds remain explicit; actual private application retains regularPacket_of_maass, sourceTrace_of_classical_bounds and the original F041 consumer; actual spectral family, complete S05, F041/F043/hUpper/S1 remain open",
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
    "conditional_original_S05_application_verified": True,
    "actual_spectral_family_constructed": False,
    "complete_S05_regularSieve_closed": False,
    "full_F041_F043_hUpper_S1_closures_added": 0,
    "parent_cache": {
        "parent_base": str(parent),
        "lean_path_sha256": parent_path_sha256,
        "accepted_commit": "7ef42e11f8095830c225e2c8d6f2f2815baeb7fd",
        "accepted_increment": "f041-regular-packet-20261209.zip",
        "accepted_increment_sha256": "e5d05f809102be30f4aa8d27ee168098bb09d6bf422488dce30cbaa926964160",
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
    assert source.is_file() and not source.is_symlink()
    raw = source.read_bytes()
    assert sha(raw) == compiled[module]["source_sha256"]
    assert compiled[module]["exit_code"] == kernels[module]["exit_code"] == 0
    assert "-DElab.async=false" in compiled[module]["command"]
    assert "-DwarningAsError=true" in compiled[module]["command"]
    command = compiled[module]["command"]
    assert command[0] == "/opt/lean/bin/lean"
    assert Path(compiled[module]["cwd"]).resolve() == w / "src"
    assert (w / "src" / command[-1]).resolve() == source
    assert Path(kernels[module]["cwd"]).resolve() == w / "src"
    assert kernels[module]["lean_path_sha256"] == sha((w / "lean-path.txt").read_bytes())
    assert kernels[module]["execution_policy"] == "serial_kernel_replay_no_dependency_rebuild"
    assert Path(command[command.index("-o") + 1]) == w / "lib" / (rel + ".olean")
    assert Path(command[command.index("-i") + 1]) == w / "lib" / (rel + ".ilean")
    assert module in kernels[module]["command"]
    assert any(Path(x).name == "leanchecker" for x in kernels[module]["command"])
    assert kernels[module]["source_sha256"] == sha(raw)
    assert kernels[module]["object_sha256"] == compiled[module]["object_sha256"]
    item = {
        "module": module, "role": role,
        "strict_compile_record_verified": True,
        "fresh_strict_compilation_this_resume": True,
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
        key = "object_sha256" if suffix == "olean" else "ilean_sha256"
        assert sha(data) == compiled[module][key] == kernels[module][key]
        item["objects"].append({"file": str(obj.relative_to(w)), "sha256": sha(data), "size": len(data)})
        paths.add(obj)
    manifest["modules"].append(item)

required = [
    "src/AuditSieveApplication.lean", "src/RestoreCheck.lean",
    "src/sieve-application-closure.json", "src/sieve-application-project-edges.json",
    "src/sieve-application-module-declarations.json",
    "compile-records.json", "kernel-records.json", "audit-record.json",
    "setup-record.json", "ROOT_CONSUMPTION.json", "REUSE_SOURCE_BINDINGS.json",
    "TERMINAL_DELTA.json", "reuse-source-metadata.json", "metadata-provenance.json",
    "MANUSCRIPT_SOURCE.json",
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
# Explicit payload whitelist: retain only the three successful strict logs,
# three successful kernel logs and successful original audit log. Candidate
# sources, probes, failed batch records and inherited cache objects stay out.
for rel in ["GITHUB_SOURCE_BINDINGS.json", "SOURCE_BINDINGS.json", "prepare_workspace.py"]:
    path = w / rel
    if path.is_file():
        paths.add(path)
selected_logs = set()
for record in list(compiled.values()) + list(kernels.values()) + [read_json("audit-record.json")]:
    assert record["exit_code"] == 0
    path = Path(record["log"])
    if not path.is_absolute():
        path = w / path
    assert path.parent == w / "logs" and path.is_file(), str(path)
    selected_logs.add(path)
assert len(selected_logs) == 7
paths.update(selected_logs)
expected_sources = {"src/" + m.replace(".", "/") + ".lean" for m in modules} | {
    "src/AuditSieveApplication.lean", "src/RestoreCheck.lean",
}
assert {str(p.relative_to(w)) for p in paths if p.suffix == ".lean"} == expected_sources
assert not any(p.stem in {"ScalarCandidate", "ContinuousMeasurableCandidate", "Probe"} for p in paths)
object_paths = {str(p.relative_to(w)) for p in paths if p.suffix in {".olean", ".ilean"}}
expected_objects = {"lib/" + m.replace(".", "/") + "." + s for m in modules for s in ["olean", "ilean"]}
assert object_paths == expected_objects and len(object_paths) == 6
paths = sorted(paths)
for path in paths:
    assert not path.is_symlink()
    raw = path.read_bytes()
    manifest["payload"][str(path.relative_to(w))] = {"sha256": sha(raw), "size": len(raw)}
manifest_path = w / "source-object-manifest.json"
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
paths.append(manifest_path)
archive = w / "f041-sieve-application-20261209.zip"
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
    "payload_count": len(paths), "source_module_count": 3, "strict_module_count": 3,
    "strict_object_count": 6, "object_count": 6,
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
