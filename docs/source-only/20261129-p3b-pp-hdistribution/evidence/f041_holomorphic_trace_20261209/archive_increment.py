"""Archive this bounded H-trace increment, then run a fresh import restore.

Usage: python3 archive_increment.py ACCEPTED_WORKSPACE
Six modules have current strict/kernel receipts. Exactly 26 other modules
are copied historical objects, bound to current source and current direct
leanchecker replay; they are never described as compiled in this round.
"""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile


BASE = "768f10dc36e35f867126a65f79ebd53581226883"
WORKSPACE = "/workspace/b-f041-holomorphic-trace-20261209-r1"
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


w = Path(sys.argv[1]).resolve()
assert str(w) == WORKSPACE


def read_json(rel):
    return json.loads((w / rel).read_text())


def workspace_file(name):
    p = Path(name)
    if not p.is_absolute():
        p = w / p
    assert p.is_file() and not p.is_symlink(), str(p)
    p.resolve().relative_to(w)
    return p


payload_files = {}


def add_payload(rel, path):
    path = workspace_file(path)
    assert rel not in payload_files or payload_files[rel] == path, rel
    payload_files[rel] = path


compiled = indexed(read_json("compile-records.json"))
kernels = indexed(read_json("kernel-records.json"))
assert set(compiled) == set(kernels) == set(MODULE_ROLES)
closure = read_json("src/holomorphic-trace-closure.json")
assert not closure["unresolved"]
assert sorted(closure["axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert read_json("audit-record.json")["exit_code"] == 0
assert read_json("ROOT_CONSUMPTION.json")["all_required_roots_consumed"]

setup = read_json("setup-record.json")
assert setup["baseline_commit"] == BASE
assert Path(setup["base"]).resolve() == w
assert str(Path(setup["parent"])) == PARENT
assert setup["parent_lean_path_sha256"] == PARENT_PATH_SHA
parent_path_file = Path(PARENT) / "lean-path.txt"
assert sha(parent_path_file.read_bytes()) == PARENT_PATH_SHA

bindings = read_json("CACHE_RECOVERY_BINDINGS.json")
selected = indexed(bindings["selected"])
identity = [{k: selected[m][k] for k in IDENTITY_FIELDS} for m in sorted(selected)]
identity_sha = sha(json.dumps(identity, sort_keys=True, separators=(",", ":")).encode())
assert identity_sha == CACHE_IDENTITY_SHA, "Historical selection changed"
assert bindings["selected_count"] == len(selected) == CACHE_COUNT
assert bindings["missing"] == [] and bindings["nonmatching_count"] == 0
assert bindings["selected_object_bytes"] == CACHE_OLEAN_BYTES
assert sum(r["object_bytes"] for r in selected.values()) == CACHE_OLEAN_BYTES
assert set(selected).isdisjoint(MODULE_ROLES)
cache_copies = indexed(read_json("historical-cache-records.json"))
cache_kernels = indexed(read_json("cache-kernel-records.json"))
assert set(cache_copies) == set(cache_kernels) == set(selected)
source_index = read_json("current-source-index.json")["tree"]


def current_blob(module):
    filename = module.rsplit(".", 1)[-1] + ".lean"
    found = [r["sha"] for r in source_index if Path(r["path"]).name == filename]
    assert len(found) == 1, module
    return found[0]


def check_kernel(record, module):
    assert record["module"] == module and record["exit_code"] == 0
    command = record["command"]
    assert module in command
    assert any(Path(str(p)).name == "leanchecker" for p in command)
    log = workspace_file(record["log"])
    add_payload(str(log.relative_to(w)), log)


manifest = {
    "base_commit": BASE,
    "branch": "codex/line-b-m001-actual-s1-20261201",
    "scope": "Same canonical H printed rows normalized to the original regularAtom/basisTerm and full holSpectrum; actual H weighted-norm summability and weighted tsum; original native geometry equality, M/C inputs, full classical instance, full trace, final CR, S03 and F041 remain explicit/open",
    "toolchain": {
        "lean": "4.33.0-rc1",
        "lean_commit": "62eed1db4d67327ec8120be05f1a1b0847d74561",
        "mathlib_commit": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
    },
    "original_object_directory": str(w / "lib"),
    "role_counts": ROLE_COUNTS,
    "restoration_is_new_mathematics": False,
    "old_dependency_rebuild_count": len(RESTORED_BLOBS),
    "selected_restoration_object_count": CACHE_COUNT,
    "selected_historical_olean_bytes": CACHE_OLEAN_BYTES,
    "historical_selection_identity_sha256": identity_sha,
    "historical_objects_compiled_this_round": False,
    "historical_verification_kind": "direct_leanchecker_replay",
    "parent_cache_objects_included": False,
    "parent_cache": {
        "parent_base": PARENT,
        "lean_path_sha256": PARENT_PATH_SHA,
        "accepted_commit": BASE,
        "accepted_increment": PARENT_ARCHIVE,
        "accepted_increment_sha256": PARENT_ARCHIVE_SHA,
        "cache_objects_copied": False,
    },
    "modules": [],
    "cached_modules": [],
    "closure": closure,
    "payload": {},
}

for module, role in MODULE_ROLES.items():
    rel = module.replace(".", "/")
    source = workspace_file(w / "src" / (rel + ".lean"))
    raw = source.read_bytes()
    record = compiled[module]
    assert record["exit_code"] == 0 and record["source_sha256"] == sha(raw)
    command = record["command"]
    assert "-DElab.async=false" in command and "-DwarningAsError=true" in command
    assert Path(command[command.index("-o") + 1]) == w / "lib" / (rel + ".olean")
    assert Path(command[command.index("-i") + 1]) == w / "lib" / (rel + ".ilean")
    if module in RESTORED_BLOBS:
        assert git_blob(raw) == current_blob(module) == RESTORED_BLOBS[module]
    check_kernel(kernels[module], module)
    item = {
        "module": module, "role": role,
        "source": "src/" + rel + ".lean",
        "source_sha256": sha(raw), "source_bytes": len(raw),
        "source_git_blob": git_blob(raw),
        "strict_compiled_this_round": True,
        "compile_record": record, "kernel_record": kernels[module], "objects": [],
    }
    add_payload(item["source"], source)
    for suffix in ["olean", "ilean"]:
        obj = workspace_file(w / "lib" / (rel + "." + suffix))
        data = obj.read_bytes()
        if suffix == "olean":
            assert sha(data) == record["object_sha256"]
        arc = "lib/" + rel + "." + suffix
        item["objects"].append({"file": arc, "sha256": sha(data), "size": len(data)})
        add_payload(arc, obj)
    manifest["modules"].append(item)

optional_ileans = 0
for module in sorted(selected):
    binding, copied, replay = selected[module], cache_copies[module], cache_kernels[module]
    rel = module.replace(".", "/")
    source = workspace_file(copied["copied_source"])
    raw = source.read_bytes()
    assert git_blob(raw) == binding["source_git_blob"] == current_blob(module)
    assert sha(raw) == binding["source_sha256"] and len(raw) == binding["source_bytes"]
    assert replay["verification_kind"] == "direct_leanchecker_replay"
    for key in ["source_git_blob", "source_sha256", "object_sha256"]:
        assert replay[key] == binding[key], (module, key)
    check_kernel(replay, module)
    objects = {}
    for obj in copied["objects"]:
        path = workspace_file(obj["file"])
        suffix = path.suffix.removeprefix(".")
        assert suffix in {"olean", "ilean"} and suffix not in objects, module
        assert path.name == module.rsplit(".", 1)[-1] + "." + suffix
        data = path.read_bytes()
        assert sha(data) == obj["sha256"] and len(data) == obj["size"]
        if suffix == "olean":
            assert sha(data) == binding["object_sha256"]
            assert len(data) == binding["object_bytes"]
        objects[suffix] = (path, {"file": "lib/" + rel + "." + suffix,
                                  "sha256": sha(data), "size": len(data)})
    assert "olean" in objects
    optional_ileans += int("ilean" in objects)
    item = {
        "module": module, "role": "selected_historical_cache",
        "source": "src/" + rel + ".lean", "source_git_blob": git_blob(raw),
        "source_sha256": sha(raw), "source_bytes": len(raw),
        "strict_compiled_this_round": False, "new_mathematics": False,
        "historical_binding": binding, "cache_kernel_record": replay,
        "source_object_binding_kind": "current_source_and_historical_object_with_direct_leanchecker_replay",
        "objects": [objects[s][1] for s in ["olean", "ilean"] if s in objects],
    }
    assert "compile_record" not in item
    add_payload(item["source"], source)
    for path, obj in objects.values():
        add_payload(obj["file"], path)
    manifest["cached_modules"].append(item)
manifest["selected_restoration_optional_ilean_count"] = optional_ileans

required = [
    "src/AuditHolomorphicTrace.lean", "src/RestoreCheck.lean",
    "src/holomorphic-trace-closure.json", "src/holomorphic-trace-project-edges.json",
    "compile-records.json", "kernel-records.json", "cache-kernel-records.json",
    "historical-cache-records.json", "CACHE_RECOVERY_BINDINGS.json", "current-source-index.json",
    "audit-record.json", "setup-record.json", "ROOT_CONSUMPTION.json", "MANUSCRIPT_SOURCE.json",
    "REUSE_SOURCE_BINDINGS.json", "TERMINAL_DELTA.json",
    "ADMISSION.md", "ADMISSION_REVIEW.md", "MATHEMATICAL_REVIEW.md",
    "H_TRACE_REUSE_REVIEW.md", "H_TRACE_SOURCE_METADATA.json", "TRACE_SUM_REUSE_REVIEW.md",
    "API_PROBE.txt", "src/CacheImportCheck.lean", "src/TraceCastDiagnostic.lean",
    "cache-import-record.json", "cast-diagnostic-record.json",
    "README.md", "RESTORE.md", "archive_increment.py", "restore_increment.py", "lean-path.txt",
    "compile_selected.py", "validate_increment.py", "build_consumption.py", "replay_cache.py",
    "prepare_workspace.py",
]
for rel in required:
    add_payload(rel, w / rel)
restore_imports = {
    word for line in (w / "src/RestoreCheck.lean").read_text().splitlines()
    if line.startswith("import ") for word in line.split()[1:]
}
assert {"ImbalancedChen.Part3ActualHolomorphicTrace", "HolomorphicTraceApplicationCheck"} <= restore_imports
for rel in ["reuse-source-metadata.json", "CACHE_RECOVERY_REVIEW.md"]:
    if (w / rel).is_file():
        add_payload(rel, w / rel)
for path in (w / "logs").rglob("*"):
    if path.is_file():
        add_payload(str(path.relative_to(w)), path)
for pattern in ["probe*-records.json", "proof*-records.json", "app*-records.json", "restore*-records.json"]:
    for path in w.glob(pattern):
        add_payload(str(path.relative_to(w)), path)

object_paths = {o["file"] for m in manifest["modules"] + manifest["cached_modules"] for o in m["objects"]}
assert {p for p in payload_files if Path(p).suffix in {".olean", ".ilean"}} == object_paths
for rel, path in sorted(payload_files.items()):
    raw = path.read_bytes()
    manifest["payload"][rel] = {"sha256": sha(raw), "size": len(raw)}
manifest_path = w / "source-object-manifest.json"
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
archive = w / "f041-holomorphic-trace-20261209.zip"
with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as bundle:
    for rel, path in sorted(payload_files.items()):
        bundle.write(path, rel)
    bundle.write(manifest_path, manifest_path.name)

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
    "payload_count": len(payload_files) + 1, "source_module_count": 6 + CACHE_COUNT,
    "strict_module_count": 6, "strict_object_count": 12, "object_count": len(object_paths),
    "role_counts": ROLE_COUNTS, "restoration_is_new_mathematics": False,
    "selected_restoration_object_count": CACHE_COUNT,
    "selected_restoration_optional_ilean_count": optional_ileans,
    "selected_historical_olean_bytes": CACHE_OLEAN_BYTES,
    "old_dependency_rebuild_count": 4, "historical_objects_compiled_this_round": False,
    "historical_direct_kernel_replay_count": CACHE_COUNT,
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
