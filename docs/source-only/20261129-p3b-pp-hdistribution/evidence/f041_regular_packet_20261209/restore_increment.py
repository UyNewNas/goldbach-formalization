"""Verify/import the B regular-packet increment against its accepted cache.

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
    "ImbalancedChen.Part3ActualRegularPacketAssembly": "new_production",
    "RegularPacketApplicationCheck": "new_private_acceptance_only",
}
assert len(manifest["modules"]) == 2
assert {m["module"]: m["role"] for m in manifest["modules"]} == expected_modules
assert sum(len(m["objects"]) for m in manifest["modules"]) == 4
expected_roles = {
    "new_production": 1, "new_private_acceptance_only": 1,
}
assert manifest["role_counts"] == expected_roles
assert {r: sum(m["role"] == r for m in manifest["modules"]) for r in expected_roles} == expected_roles
assert manifest["base_commit"] == "235fefcc2d50d7fd536f92e18cf7e179d010798d"
parent = manifest["parent_cache"]
assert parent["accepted_commit"] == "235fefcc2d50d7fd536f92e18cf7e179d010798d"
assert parent["accepted_increment"] == "f041-holomorphic-trace-20261209.zip"
assert parent["accepted_increment_sha256"] == "5f92de94b0949846668909fde4dcd880b23cb6c11ce55e0238f398531b5f1de9"
parent_path_sha256 = hashlib.sha256(old_path_file.read_bytes()).hexdigest()
assert parent_path_sha256 == parent["lean_path_sha256"], "Parent lean-path bytes differ"
assert parent_path_sha256 == "0ac1746fef86b2259d6f26418f06e4156ac8b7437235706b3b556ff11e58708c"
assert parent["parent_base"] == "/workspace/b-f041-holomorphic-trace-20261209-r1"
assert manifest["restoration_is_new_mathematics"] is False
assert manifest["selected_restoration_object_count"] == 0
assert manifest["old_dependency_rebuild_count"] == 0
assert manifest["parent_cache_objects_included"] is False
original_new_lib = str(Path(manifest["original_object_directory"]).resolve())
assert original_new_lib not in [str(Path(p).resolve()) for p in old_roots]
for rel, expected in manifest["payload"].items():
    path = restored / rel
    assert path.is_file() and not path.is_symlink(), rel
    raw = path.read_bytes()
    assert len(raw) == expected["size"], rel
    assert hashlib.sha256(raw).hexdigest() == expected["sha256"], rel

def read_json(rel):
    return json.loads((restored / rel).read_text())


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def indexed(records):
    result = {r["module"]: r for r in records}
    assert len(result) == len(records), "Duplicate module records"
    return result


compiled = indexed(read_json("compile-records.json"))
kernels = indexed(read_json("kernel-records.json"))
assert set(compiled) == set(kernels) == set(expected_modules)
original_workspace = Path(original_new_lib).parent
object_paths = set()
for item in manifest["modules"]:
    module = item["module"]
    rel = module.replace(".", "/")
    assert item["source"] == "src/" + rel + ".lean"
    raw = (restored / item["source"]).read_bytes()
    assert sha(raw) == item["source_sha256"] and len(raw) == item["source_bytes"]
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == item["source_git_blob"]
    assert item["strict_compile_record_verified"] is True
    assert item["fresh_strict_compilation_this_resume"] is (module == "RegularPacketApplicationCheck")
    assert item["compile_record"] == compiled[module]
    assert item["kernel_record"] == kernels[module]
    strict, kernel = compiled[module], kernels[module]
    assert strict["exit_code"] == kernel["exit_code"] == 0
    assert strict["source_sha256"] == kernel["source_sha256"] == item["source_sha256"]
    assert strict["object_sha256"] == kernel["object_sha256"]
    command = strict["command"]
    assert "-DElab.async=false" in command and "-DwarningAsError=true" in command
    assert Path(command[command.index("-o") + 1]) == Path(original_new_lib) / (rel + ".olean")
    assert Path(command[command.index("-i") + 1]) == Path(original_new_lib) / (rel + ".ilean")
    assert module in kernel["command"]
    assert any(Path(x).name == "leanchecker" for x in kernel["command"])
    assert kernel["execution_policy"] == "serial_kernel_replay_no_dependency_rebuild"
    for record in [strict, kernel]:
        log = Path(record["log"])
        log_rel = str(log.relative_to(original_workspace)) if log.is_absolute() else str(log)
        assert log_rel in manifest["payload"], log_rel
    expected_files = {"lib/" + rel + ".olean", "lib/" + rel + ".ilean"}
    assert len(item["objects"]) == 2
    assert {obj["file"] for obj in item["objects"]} == expected_files
    for obj in item["objects"]:
        assert manifest["payload"][obj["file"]] == {"sha256": obj["sha256"], "size": obj["size"]}
        if obj["file"].endswith(".olean"):
            assert obj["sha256"] == strict["object_sha256"]
        object_paths.add(obj["file"])
assert len(object_paths) == 4
assert {p for p in manifest["payload"] if Path(p).suffix in {".olean", ".ilean"}} == object_paths
closure = read_json("src/regular-packet-closure.json")
assert closure == manifest["closure"] and closure["unresolved"] == []
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert read_json("audit-record.json")["exit_code"] == 0
consumption = read_json("ROOT_CONSUMPTION.json")
assert consumption["all_required_roots_consumed"] is True
assert consumption["path_edge_kind"] == "value_only"
assert consumption["transitive_type_and_value_closure"] == closure
assert consumption["root"] == closure["root"]
ordered = consumption["required_ordered_value_paths"]
assert set(ordered) == {
    "canonical_H_packet", "uniform_divisor_absorption",
    "positive_discrete_measure_assembly", "original_continuous_packet",
    "original_sieve_local_integrability", "original_trace_convergence",
    "original_F041_consumer",
}
edges = read_json("src/regular-packet-project-edges.json")
by_name = {entry["declaration"]: entry for entry in edges}
assert len(by_name) == len(edges)
module_map = {}
for name, entry in by_name.items():
    module_map.setdefault(entry["module"], []).append(name)
module_map = {m: sorted(names) for m, names in sorted(module_map.items())}
assert module_map == read_json("src/regular-packet-module-declarations.json")
assert set(module_map) == set(closure["project_modules"])
assert sum(len(names) for names in module_map.values()) == closure["project_declarations"]
for record in ordered.values():
    path, stages = record["actual_value_path"], record["required_stages"]
    assert path[0] == stages[0] == closure["root"] and path[-1] == stages[-1]
    for source, dependency in zip(path, path[1:]):
        assert dependency in by_name[source]["value"], (source, dependency)
    position = -1
    for stage in stages:
        position = path.index(stage, position + 1)
for target, path in consumption["actual_value_paths"].items():
    assert path[0] == closure["root"] and path[-1] == target
    for source, dependency in zip(path, path[1:]):
        assert dependency in by_name[source]["value"], (source, dependency)
assert len(consumption["actual_value_paths"]) == 12
assert read_json("audit-record.json")["audit_source_sha256"] == sha((restored / "src/AuditRegularPacket.lean").read_bytes())
assert consumption["old_dependency_rebuild_count"] == 0
restore_imports = {
    word for line in (restored / "src/RestoreCheck.lean").read_text().splitlines()
    if line.startswith("import ") for word in line.split()[1:]
}
assert set(expected_modules) <= restore_imports

# Resolve the namespace from the extracted overlay first. Preserve the original
# old-cache precedence for all other imports. All four selected objects remain
# real extracted files. No dependency object is copied, restored, or rebuilt.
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

# The same consumed accepted dependencies must still resolve to their pinned
# objects through the fresh overlay; no original new-module directory is used.
reuse = read_json("reuse-source-metadata.json")
assert len({r["module"] for r in reuse}) == len(reuse)
for entry in reuse:
    assert entry["role"] == "cached_accepted" and entry["rebuilt"] is False
    path = restored / "lib" / (entry["module"].replace(".", "/") + ".olean")
    assert path.is_file(), entry["module"]
    assert sha(path.read_bytes()) == entry["expected_object_sha256"], entry["module"]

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
    "extracted_real_objects": 4,
    "source_module_count": 2,
    "strict_module_count": 2,
    "strict_real_object_count": 4,
    "role_counts": expected_roles,
    "restoration_is_new_mathematics": False,
    "selected_restoration_object_count": 0,
    "old_dependency_rebuild_count": 0,
    "dependency_rebuild_count_during_restore": 0,
    "parent_cache_objects_included": False,
    "unchanged_import_aliases": aliases,
    "reused_object_hash_bindings_checked": len(reuse),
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
