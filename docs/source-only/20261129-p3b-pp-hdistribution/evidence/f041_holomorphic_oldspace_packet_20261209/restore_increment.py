"""Verify/import the B holomorphic-oldspace increment against its accepted cache.

Usage: python3 restore_increment.py ARCHIVE NEW_DIRECTORY OLD_LEAN_PATH_FILE
Optional fourth argument: exact pinned Lean executable (default /opt/lean/bin/lean).
OLD_LEAN_PATH_FILE names the already accepted dependency cache. This script
does not download, copy, or rebuild that cache; it links unchanged imports only.
"""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import subprocess
import sys
import time
import zipfile


archive = Path(sys.argv[1]).resolve()
restored = Path(sys.argv[2]).resolve()
old_path_file = Path(sys.argv[3]).resolve()
lean = sys.argv[4] if len(sys.argv) > 4 else "/opt/lean/bin/lean"
assert not restored.exists(), "Use a fresh extraction directory"
old_roots = old_path_file.read_text().strip().split(os.pathsep)
assert old_roots and any(Path(p).is_dir() for p in old_roots)
absent_old_roots = [p for p in old_roots if not Path(p).is_dir()]
with zipfile.ZipFile(archive) as bundle:
    assert bundle.testzip() is None
    names = bundle.namelist()
    assert len(names) == len(set(names)), "Duplicate archive paths"
    for item in bundle.infolist():
        path = PurePosixPath(item.filename)
        assert not path.is_absolute() and ".." not in path.parts
        assert "\\" not in item.filename and str(path) not in ("", ".")
        assert not stat.S_ISLNK(item.external_attr >> 16), "Symlink archive entry"
    bundle.extractall(restored)
manifest = json.loads((restored / "source-object-manifest.json").read_text())
assert set(names) == set(manifest["payload"]) | {"source-object-manifest.json"}
expected_modules = {
    "ImbalancedChen.Part3NativeHolomorphicFourierNormalization": "unchanged_source_restoration",
    "ImbalancedChen.Part3OriginalHolomorphicCuspFrames": "unchanged_source_restoration",
    "ImbalancedChen.Part3OriginalHolomorphicFiniteDimension": "unchanged_source_restoration",
    "ImbalancedChen.Part3Gamma0QuotientContinuousFaithfulness": "unchanged_source_restoration",
    "ImbalancedChen.Part3OriginalHolomorphicPeterssonSpace": "unchanged_source_restoration",
    "ImbalancedChen.Part3OriginalPeterssonFourierFactors": "unchanged_source_restoration",
    "ImbalancedChen.Part3OriginalPeterssonPretrace": "unchanged_source_restoration",
    "ImbalancedChen.Part3ActualHolomorphicOldspacePacket": "new_production",
    "HolomorphicOldspaceApplicationCheck": "new_private_acceptance_only",
}
assert len(manifest["modules"]) == 9
assert {m["module"]: m["role"] for m in manifest["modules"]} == expected_modules
assert sum(len(m["objects"]) for m in manifest["modules"]) == 18
expected_roles = {
    "unchanged_source_restoration": 7,
    "new_production": 1, "new_private_acceptance_only": 1,
}
assert manifest["role_counts"] == expected_roles
assert {r: sum(m["role"] == r for m in manifest["modules"]) for r in expected_roles} == expected_roles
assert manifest["base_commit"] == "c79d26d39a0b73715012d394761365549ebc8a7f"
parent = manifest["parent_cache"]
assert parent["accepted_commit"] == "65b04d3f9cbd0ac8997a727aa02c3b760a91864b"
assert parent["accepted_increment_sha256"] == "302c11e50b2543385c7c51eeaf72e47e5c3d726c597db37753493f15fdd01eab"
parent_path_sha256 = hashlib.sha256(old_path_file.read_bytes()).hexdigest()
assert parent_path_sha256 == parent["lean_path_sha256"], "Parent lean-path bytes differ"
original_new_lib = str(Path(manifest["original_object_directory"]).resolve())
assert original_new_lib not in [str(Path(p).resolve()) for p in old_roots]
for item in manifest["modules"]:
    command = item["compile_record"]["command"]
    output_path = command[command.index("-o") + 1]
    object_relative = item["objects"][0]["file"]
    assert output_path.endswith(object_relative)
    recorded_lib = str((Path(output_path[:-len(object_relative)]) / "lib").resolve())
    assert recorded_lib == original_new_lib
for rel, expected in manifest["payload"].items():
    path = restored / rel
    assert path.is_file() and not path.is_symlink(), rel
    raw = path.read_bytes()
    assert len(raw) == expected["size"], rel
    assert hashlib.sha256(raw).hexdigest() == expected["sha256"], rel

# Resolve the namespace from the extracted overlay first. Preserve the original
# old-cache precedence for all other imports. All eighteen selected objects
# remain real extracted files, including fourteen from unchanged source
# restorations. No additional dependency object is copied or rebuilt.
aliases = 0
for root in old_roots:
    namespace = Path(root) / "ImbalancedChen"
    if not namespace.is_dir():
        continue
    for source in sorted(namespace.rglob("*")):
        if not source.is_file():
            continue
        target = restored / "lib" / "ImbalancedChen" / source.relative_to(namespace)
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(source.resolve())
            aliases += 1
for item in manifest["modules"]:
    for obj in item["objects"]:
        path = restored / obj["file"]
        assert path.is_file() and not path.is_symlink(), obj["file"]
        assert hashlib.sha256(path.read_bytes()).hexdigest() == obj["sha256"]

env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(restored / "lib")] + old_roots))
command = ["/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x", lean,
           "-DElab.async=false", "-DwarningAsError=true", "RestoreCheck.lean"]
log = restored / "restore-import.log"
begin = time.monotonic()
with log.open("w") as output:
    run = subprocess.run(command, cwd=restored / "src", env=env,
                         stdout=output, stderr=subprocess.STDOUT)
report = {
    "archive_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
    "restored_path": str(restored),
    "zip_integrity": "PASS",
    "all_payload_hashes": "PASS",
    "extracted_real_objects": 18,
    "source_module_count": 9,
    "role_counts": expected_roles,
    "restoration_is_new_mathematics": False,
    "selected_restoration_object_count": 14,
    "parent_cache_objects_included": False,
    "unchanged_import_aliases": aliases,
    "old_path_file": str(old_path_file),
    "parent_lean_path_sha256": parent_path_sha256,
    "absent_old_path_components_preserved": absent_old_roots,
    "command": command,
    "exit_code": run.returncode,
    "elapsed_seconds": time.monotonic() - begin,
    "original_new_object_directory_in_lean_path": False,
    "log": str(log),
}
(restored / "restore-record.json").write_text(json.dumps(report, indent=2) + "\n")
print(log.read_text(), flush=True)
print(json.dumps(report), flush=True)
raise SystemExit(run.returncode)
