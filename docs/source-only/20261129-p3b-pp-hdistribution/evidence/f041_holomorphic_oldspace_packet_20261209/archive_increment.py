"""Archive the nine accepted B holomorphic-oldspace modules, then restore them.

Usage: python3 archive_increment.py ACCEPTED_WORKSPACE
Seven sources are unchanged restorations, one is new production, and one is
a private acceptance application. Other dependencies use the accepted cache.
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
    "ImbalancedChen.Part3NativeHolomorphicFourierNormalization",
    "ImbalancedChen.Part3OriginalHolomorphicCuspFrames",
    "ImbalancedChen.Part3OriginalHolomorphicFiniteDimension",
    "ImbalancedChen.Part3Gamma0QuotientContinuousFaithfulness",
    "ImbalancedChen.Part3OriginalHolomorphicPeterssonSpace",
    "ImbalancedChen.Part3OriginalPeterssonFourierFactors",
    "ImbalancedChen.Part3OriginalPeterssonPretrace",
    "ImbalancedChen.Part3ActualHolomorphicOldspacePacket",
    "HolomorphicOldspaceApplicationCheck",
]
roles = ["unchanged_source_restoration"] * 7 + [
    "new_production", "new_private_acceptance_only",
]
role_counts = {
    "unchanged_source_restoration": 7,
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
closure = read_json("src/holomorphic-oldspace-closure.json")
assert not closure["unresolved"]
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert read_json("audit-record.json")["exit_code"] == 0
assert read_json("ROOT_CONSUMPTION.json")["all_required_roots_consumed"]
setup = read_json("setup-record.json")
assert setup["baseline_commit"] == "c79d26d39a0b73715012d394761365549ebc8a7f"
assert Path(setup["base"]).resolve() == w
assert setup["restored_source_count"] == 7
parent = Path(setup["parent"])
assert str(parent) == "/workspace/b-f041-continuous-packet-20261208-r1"
parent_path_file = parent / "lean-path.txt"
# The coordinator measures this exact file and supplies the setup field before
# packaging. A missing value is a failure, never a guessed parent-cache binding.
parent_path_sha256 = setup["parent_lean_path_sha256"]
assert len(parent_path_sha256) == 64
assert all(c in "0123456789abcdef" for c in parent_path_sha256)
assert sha(parent_path_file.read_bytes()) == parent_path_sha256
reuse_metadata = read_json("reuse-source-metadata.json")
restorations = {
    r["module"]: r for r in reuse_metadata
    if r["role"] == "unchanged_source_restoration"
}
assert len(restorations) == 7 and set(restorations) == set(modules[:7])

manifest = {
    "base_commit": setup["baseline_commit"],
    "branch": "codex/line-b-m001-actual-s1-20261201",
    "scope": "Actual positive holomorphic oldspace finite Cauchy-Parseval comparison with original printed coefficients, cusp-one phase, finite J, weight and cutoff; unit norms, expansion and raw ABL coefficient inputs remain explicit; not full hDiscretePacket, S03 or F041 closure",
    "toolchain": {
        "lean": "4.33.0-rc1",
        "lean_commit": "62eed1db4d67327ec8120be05f1a1b0847d74561",
        "mathlib_commit": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
    },
    "original_object_directory": str(w / "lib"),
    "role_counts": role_counts,
    "restoration_is_new_mathematics": False,
    "selected_restoration_object_count": 14,
    "parent_cache_objects_included": False,
    "unchanged_import_source_bindings": "REUSE_SOURCE_BINDINGS.json",
    "terminal_delta_receipt": "TERMINAL_DELTA.json",
    "parent_cache": {
        "parent_base": str(parent),
        "lean_path_sha256": parent_path_sha256,
        "accepted_commit": "65b04d3f9cbd0ac8997a727aa02c3b760a91864b",
        "accepted_increment": "f041-continuous-packet-20261208.zip",
        "accepted_increment_sha256": "302c11e50b2543385c7c51eeaf72e47e5c3d726c597db37753493f15fdd01eab",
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
    item = {
        "module": module, "role": role,
        "source": str(source.relative_to(w)),
        "source_sha256": sha(raw), "source_bytes": len(raw),
        "source_git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "compile_record": compiled[module], "kernel_record": kernels[module],
        "objects": [],
    }
    if role == "unchanged_source_restoration":
        binding = restorations[module]
        assert item["source_sha256"] == binding["source_sha256"], module
        assert item["source_git_blob"] == binding["git_blob"], module
        item["restored_source_binding"] = binding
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
    "src/AuditHolomorphicOldspace.lean", "src/RestoreCheck.lean",
    "src/holomorphic-oldspace-closure.json", "src/holomorphic-oldspace-project-edges.json",
    "compile-records.json", "kernel-records.json", "audit-record.json",
    "setup-record.json", "ROOT_CONSUMPTION.json", "REUSE_SOURCE_BINDINGS.json",
    "TERMINAL_DELTA.json",
    "reuse-source-metadata.json",
    "ADMISSION.md", "MATHEMATICAL_REVIEW.md", "README.md", "RESTORE.md",
    "archive_increment.py", "restore_increment.py", "lean-path.txt",
    "compile_selected.py", "validate_increment.py", "build_consumption.py",
]:
    path = w / rel
    assert path.is_file(), rel
    paths.add(path)
paths.update(p for p in (w / "logs").rglob("*") if p.is_file())
for pattern in ["deps*-records.json", "proof*-records.json", "app*-records.json"]:
    paths.update(w.glob(pattern))
paths = sorted(paths)
for path in paths:
    assert not path.is_symlink()
    raw = path.read_bytes()
    manifest["payload"][str(path.relative_to(w))] = {"sha256": sha(raw), "size": len(raw)}
manifest_path = w / "source-object-manifest.json"
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
paths.append(manifest_path)
archive = w / "f041-holomorphic-oldspace-20261209.zip"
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
    "payload_count": len(paths), "source_module_count": 9, "object_count": 18,
    "role_counts": role_counts,
    "restoration_is_new_mathematics": False,
    "selected_restoration_object_count": 14,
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
