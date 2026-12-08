"""Verify/import the bounded H-trace archive using the accepted parent cache.

Usage: python3 restore_increment.py ARCHIVE NEW_DIRECTORY OLD_LEAN_PATH_FILE
Optional fourth argument: pinned Lean executable (default /opt/lean/bin/lean).
The fresh overlay contains six strictly compiled modules and exactly 26
historical oleans. Parent dependencies are linked, never copied or rebuilt.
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


BASE = "768f10dc36e35f867126a65f79ebd53581226883"
PARENT = "/workspace/b-f041-holomorphic-measure-20261209-r1"
PARENT_PATH_SHA = "0e40524b52d929b47dd907cee33cce0f7d5130eb56441dd936ff3746f85f46d0"
PARENT_ARCHIVE = "f041-holomorphic-measure-20261209.zip"
PARENT_ARCHIVE_SHA = "cc29977517b8e97828a7cf4cf1e9d48f8804489c59bb83f73e25ee22fe277f4a"
CACHE_IDENTITY_SHA = "89abcbf6485bc2de002ef62ee3faa50f49d9ee45ca1173ec4ec6ff2ecebe7046"
CACHE_COUNT = 26
CACHE_OLEAN_BYTES = 11673464
RESTORED_BLOBS = {
    "ImbalancedChen.Part3OriginalPeterssonHighStrip": "708b8a4d0087779205ce0c0e02b3fa64d72379f8",
    "ImbalancedChen.Part3OriginalHighStripFourierMass": "e2dd76ce7d93a1b5fa7b59b4374a02f32898e610",
    "ImbalancedChen.Part3OriginalHolomorphicBasisMass": "d1703c256198dfa79ce155168b677f3367bc59c2",
    "ImbalancedChen.Part3OriginalHolomorphicWeightSum": "dd7f9b18027f53db3be1ccbed76398f29cce0f31",
}
MODULE_ROLES = {
    **{m: "unchanged_source_restoration" for m in RESTORED_BLOBS},
    "ImbalancedChen.Part3ActualHolomorphicTrace": "new_production",
    "HolomorphicTraceApplicationCheck": "new_private_acceptance_only",
}
ROLE_COUNTS = {
    "unchanged_source_restoration": 4,
    "new_production": 1,
    "new_private_acceptance_only": 1,
    "selected_historical_cache": CACHE_COUNT,
}
IDENTITY_FIELDS = (
    "module", "source_git_blob", "source_sha256", "source_bytes",
    "object_sha256", "object_bytes",
)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def indexed(records):
    if isinstance(records, dict):
        records = records["records"]
    result = {r["module"]: r for r in records}
    assert len(result) == len(records), "Duplicate module receipt"
    return result


archive = Path(sys.argv[1]).resolve()
restored = Path(sys.argv[2]).resolve()
old_path_file = Path(sys.argv[3]).resolve()
lean = sys.argv[4] if len(sys.argv) > 4 else "/opt/lean/bin/lean"
assert not restored.exists(), "Use a fresh extraction directory"
assert sha(old_path_file.read_bytes()) == PARENT_PATH_SHA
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


def read_json(rel):
    return json.loads((restored / rel).read_text())


manifest = read_json("source-object-manifest.json")
assert set(names) == set(manifest["payload"]) | {"source-object-manifest.json"}
for rel, expected in manifest["payload"].items():
    path = restored / rel
    assert path.is_file() and not path.is_symlink(), rel
    raw = path.read_bytes()
    assert len(raw) == expected["size"] and sha(raw) == expected["sha256"], rel

assert manifest["base_commit"] == BASE and manifest["role_counts"] == ROLE_COUNTS
assert manifest["restoration_is_new_mathematics"] is False
assert manifest["old_dependency_rebuild_count"] == 4
assert manifest["selected_restoration_object_count"] == CACHE_COUNT
assert manifest["historical_objects_compiled_this_round"] is False
assert manifest["historical_verification_kind"] == "direct_leanchecker_replay"
assert manifest["historical_selection_identity_sha256"] == CACHE_IDENTITY_SHA
assert manifest["selected_historical_olean_bytes"] == CACHE_OLEAN_BYTES
assert manifest["parent_cache_objects_included"] is False
parent = manifest["parent_cache"]
assert parent["parent_base"] == PARENT and parent["accepted_commit"] == BASE
assert parent["accepted_increment"] == PARENT_ARCHIVE
assert parent["accepted_increment_sha256"] == PARENT_ARCHIVE_SHA
assert parent["lean_path_sha256"] == PARENT_PATH_SHA
original_new_lib = str(Path(manifest["original_object_directory"]).resolve())
original_workspace = Path(original_new_lib).parent
assert original_new_lib not in [str(Path(p).resolve()) for p in old_roots]

compiled = indexed(read_json("compile-records.json"))
kernels = indexed(read_json("kernel-records.json"))
strict = indexed(manifest["modules"])
assert set(compiled) == set(kernels) == set(strict) == set(MODULE_ROLES)
assert {m: r["role"] for m, r in strict.items()} == MODULE_ROLES
bindings = read_json("CACHE_RECOVERY_BINDINGS.json")
selected = indexed(bindings["selected"])
identity = [{k: selected[m][k] for k in IDENTITY_FIELDS} for m in sorted(selected)]
assert sha(json.dumps(identity, sort_keys=True, separators=(",", ":")).encode()) == CACHE_IDENTITY_SHA
assert bindings["selected_count"] == len(selected) == CACHE_COUNT
assert bindings["missing"] == [] and bindings["nonmatching_count"] == 0
assert sum(r["object_bytes"] for r in selected.values()) == CACHE_OLEAN_BYTES
cached = indexed(manifest["cached_modules"])
cache_replays = indexed(read_json("cache-kernel-records.json"))
assert set(cached) == set(cache_replays) == set(selected)
assert set(cached).isdisjoint(strict)
source_index = read_json("current-source-index.json")["tree"]


def current_blob(module):
    filename = module.rsplit(".", 1)[-1] + ".lean"
    found = [r["sha"] for r in source_index if Path(r["path"]).name == filename]
    assert len(found) == 1, module
    return found[0]


def check_kernel(record, module):
    assert record["module"] == module and record["exit_code"] == 0
    assert module in record["command"]
    assert any(Path(str(p)).name == "leanchecker" for p in record["command"])
    log = Path(record["log"])
    rel = str(log.relative_to(original_workspace)) if log.is_absolute() else str(log)
    assert rel in manifest["payload"], rel


def check_source(item):
    rel = item["module"].replace(".", "/")
    assert item["source"] == "src/" + rel + ".lean"
    raw = (restored / item["source"]).read_bytes()
    assert sha(raw) == item["source_sha256"] and len(raw) == item["source_bytes"]
    assert git_blob(raw) == item["source_git_blob"]


object_paths = set()
for module, item in strict.items():
    check_source(item)
    assert item["strict_compiled_this_round"] is True
    assert item["compile_record"] == compiled[module]
    assert item["kernel_record"] == kernels[module]
    record = compiled[module]
    assert record["exit_code"] == 0 and record["source_sha256"] == item["source_sha256"]
    command = record["command"]
    assert "-DElab.async=false" in command and "-DwarningAsError=true" in command
    rel = module.replace(".", "/")
    expected_files = {"lib/" + rel + ".olean", "lib/" + rel + ".ilean"}
    assert {o["file"] for o in item["objects"]} == expected_files
    assert len(item["objects"]) == 2
    assert Path(command[command.index("-o") + 1]) == Path(original_new_lib) / (rel + ".olean")
    assert Path(command[command.index("-i") + 1]) == Path(original_new_lib) / (rel + ".ilean")
    if module in RESTORED_BLOBS:
        assert item["source_git_blob"] == current_blob(module) == RESTORED_BLOBS[module]
    check_kernel(kernels[module], module)
    for obj in item["objects"]:
        object_paths.add(obj["file"])
        assert manifest["payload"][obj["file"]] == {"sha256": obj["sha256"], "size": obj["size"]}
        if obj["file"].endswith(".olean"):
            assert obj["sha256"] == record["object_sha256"]

optional_ileans = 0
for module, item in cached.items():
    check_source(item)
    binding, replay = selected[module], cache_replays[module]
    assert item["role"] == "selected_historical_cache"
    assert item["strict_compiled_this_round"] is False and item["new_mathematics"] is False
    assert "compile_record" not in item
    assert item["historical_binding"] == binding and item["cache_kernel_record"] == replay
    assert item["source_git_blob"] == binding["source_git_blob"] == current_blob(module)
    assert item["source_sha256"] == binding["source_sha256"]
    assert item["source_bytes"] == binding["source_bytes"]
    assert replay["verification_kind"] == "direct_leanchecker_replay"
    for key in ["source_git_blob", "source_sha256", "object_sha256"]:
        assert replay[key] == binding[key]
    check_kernel(replay, module)
    rel = module.replace(".", "/")
    objects = {Path(o["file"]).suffix: o for o in item["objects"]}
    assert len(objects) == len(item["objects"])
    assert set(objects) in [{".olean"}, {".olean", ".ilean"}]
    optional_ileans += int(".ilean" in objects)
    for suffix, obj in objects.items():
        assert obj["file"] == "lib/" + rel + suffix
        assert manifest["payload"][obj["file"]] == {"sha256": obj["sha256"], "size": obj["size"]}
        if suffix == ".olean":
            assert obj["sha256"] == binding["object_sha256"] and obj["size"] == binding["object_bytes"]
        object_paths.add(obj["file"])
assert manifest["selected_restoration_optional_ilean_count"] == optional_ileans
assert {p for p in manifest["payload"] if Path(p).suffix in {".olean", ".ilean"}} == object_paths
assert len(object_paths) == 12 + CACHE_COUNT + optional_ileans
closure = read_json("src/holomorphic-trace-closure.json")
assert closure == manifest["closure"] and not closure["unresolved"]
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert read_json("audit-record.json")["exit_code"] == 0
assert read_json("ROOT_CONSUMPTION.json")["all_required_roots_consumed"]
restore_imports = {
    word for line in (restored / "src/RestoreCheck.lean").read_text().splitlines()
    if line.startswith("import ") for word in line.split()[1:]
}
assert {"ImbalancedChen.Part3ActualHolomorphicTrace", "HolomorphicTraceApplicationCheck"} <= restore_imports

# Use real extracted objects first. Only unchanged imports are linked from
# accepted parent roots; no historical 214-object directory is added or scanned.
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
for rel in object_paths:
    path = restored / rel
    assert path.is_file() and not path.is_symlink(), rel
    assert sha(path.read_bytes()) == manifest["payload"][rel]["sha256"]

env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(restored / "lib")] + old_roots))
command = ["/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x", lean,
           "-DElab.async=false", "-DwarningAsError=true", "RestoreCheck.lean"]
log = restored / "restore-import.log"
begin = time.monotonic()
with log.open("w") as output:
    run = subprocess.run(command, cwd=restored / "src", env=env,
                         stdout=output, stderr=subprocess.STDOUT)
report = {
    "archive_sha256": sha(archive.read_bytes()), "restored_path": str(restored),
    "zip_integrity": "PASS", "all_payload_hashes": "PASS",
    "extracted_real_objects": len(object_paths), "strict_real_object_count": 12,
    "source_module_count": 6 + CACHE_COUNT, "strict_module_count": 6,
    "role_counts": ROLE_COUNTS, "restoration_is_new_mathematics": False,
    "selected_restoration_object_count": CACHE_COUNT,
    "selected_restoration_optional_ilean_count": optional_ileans,
    "selected_historical_olean_bytes": CACHE_OLEAN_BYTES,
    "historical_direct_kernel_replay_count": CACHE_COUNT,
    "historical_objects_compiled_this_round": False,
    "old_dependency_rebuild_count": 4, "dependency_rebuild_count_during_restore": 0,
    "parent_cache_objects_included": False, "unchanged_import_aliases": aliases,
    "old_path_file": str(old_path_file), "parent_lean_path_sha256": PARENT_PATH_SHA,
    "absent_old_path_components_preserved": absent_old_roots,
    "command": command, "exit_code": run.returncode,
    "elapsed_seconds": time.monotonic() - begin,
    "original_new_object_directory_in_lean_path": False,
    "additional_historical_cache_roots": [], "log": str(log),
}
(restored / "restore-record.json").write_text(json.dumps(report, indent=2) + "\n")
print(log.read_text(), flush=True)
print(json.dumps(report), flush=True)
raise SystemExit(run.returncode)
