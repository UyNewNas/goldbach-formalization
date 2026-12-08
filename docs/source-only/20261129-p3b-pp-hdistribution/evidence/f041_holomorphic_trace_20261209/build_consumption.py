"""Bind the original actual H trace application to proof-value paths and exact objects.

Adapted from the accepted H-measure checker. This checker does not compile.
Current strict restorations, historical cache reuse, and parent accepted
objects have separate provenance and validation records.
"""
from collections import deque
import hashlib
import json
from pathlib import Path
import re
import sys


NAMESPACE = "ImbalancedChen.Part3.M001.F041Drappeau20261203"
WEIGHT_NAMESPACE = "ImbalancedChen.Part3.OriginalHolomorphicWeightSum20261112"
PRODUCTION_MODULE = "ImbalancedChen.Part3ActualHolomorphicTrace"
APPLICATION_MODULE = "HolomorphicTraceApplicationCheck"
APPLICATION_DECLARATION = NAMESPACE + ".checked_original_holomorphic_trace"
MEASURE_MODULE = "ImbalancedChen.Part3ActualHolomorphicPacketMeasure"
WEIGHT_SUM_MODULE = "ImbalancedChen.Part3OriginalHolomorphicWeightSum"
WEIGHTED_MODULE = "ImbalancedChen.Part3OriginalWeightedPetersson"
PROJECTION_MODULE = "ImbalancedChen.Part3OriginalHolomorphicProjectionMarks"
PETERSSON_MODULE = "ImbalancedChen.Part3OriginalHolomorphicPeterssonSpace"
CUSP_FRAMES_MODULE = "ImbalancedChen.Part3OriginalHolomorphicCuspFrames"
FRAME_MODULE = "ImbalancedChen.Part3OriginalPoincareFrame"
SIGNED_TRACE_MODULE = "ImbalancedChen.P3BM001ActualSquareE2W4DrappeauSignedTrace"
BASE_COMMIT = "768f10dc36e35f867126a65f79ebd53581226883"
PARENT_COMMIT = BASE_COMMIT
BUILD_WORKSPACE = "/workspace/b-f041-holomorphic-trace-20261209-r1"
PARENT_CACHE = "/workspace/b-f041-holomorphic-measure-20261209-r1"
PARENT_ARCHIVE = "f041-holomorphic-measure-20261209.zip"
PARENT_ARCHIVE_SHA256 = "cc29977517b8e97828a7cf4cf1e9d48f8804489c59bb83f73e25ee22fe277f4a"
PARENT_LEAN_PATH_SHA256 = "0e40524b52d929b47dd907cee33cce0f7d5130eb56441dd936ff3746f85f46d0"
PARENT_MANIFEST_SHA256 = "73c13b68ad27ba1968dd9d42b29438e019c8444570656e707ca2b83e35cc88af"
PARENT_REUSE_METADATA_SHA256 = "d6f6a8438b66b52557df4ea1def5c884e7b6b2d95804ff5c7d74cc12bed8f162"
REPO_PREFIX = "docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/"
DIRECT_PROJECT_IMPORTS = {MEASURE_MODULE, WEIGHT_SUM_MODULE}
RESTORED_BLOBS = {
    "ImbalancedChen.Part3OriginalPeterssonHighStrip": "708b8a4d0087779205ce0c0e02b3fa64d72379f8",
    "ImbalancedChen.Part3OriginalHighStripFourierMass": "e2dd76ce7d93a1b5fa7b59b4374a02f32898e610",
    "ImbalancedChen.Part3OriginalHolomorphicBasisMass": "d1703c256198dfa79ce155168b677f3367bc59c2",
    WEIGHT_SUM_MODULE: "dd7f9b18027f53db3be1ccbed76398f29cce0f31",
}
REQUIRED_SHORT = [
    "holomorphic_trace_scale_sq",
    "holomorphic_trace_row_scaled",
    "holomorphic_trace_atom_positive",
    "holomorphic_trace_atom_negative",
    "holomorphic_trace_sum",
]
DEFINITION_SHORT = ["holomorphicTraceScale"]
# Module plus exact scoped name identifies private declarations without
# guessing a private numeric discriminator. Paths never use type edges.
ACCEPTED_SPECS = [
    (WEIGHT_SUM_MODULE, WEIGHT_NAMESPACE + ".holomorphic_absolute"),
    (CUSP_FRAMES_MODULE, "ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.sieveCoeff_eq_scaled_R"),
    (PETERSSON_MODULE, "ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.formsBasis"),
    (CUSP_FRAMES_MODULE, "ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.frameR"),
    (CUSP_FRAMES_MODULE, "ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.sieveCoeff"),
    (FRAME_MODULE, "ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110.originalFrame"),
    (SIGNED_TRACE_MODULE, NAMESPACE + ".regularAtom"),
    (SIGNED_TRACE_MODULE, NAMESPACE + ".row"),
    (SIGNED_TRACE_MODULE, NAMESPACE + ".multiplier"),
    (SIGNED_TRACE_MODULE, NAMESPACE + ".termwise_trace"),
    (MEASURE_MODULE, NAMESPACE + ".holomorphicRow"),
    (MEASURE_MODULE, NAMESPACE + ".holomorphicWeight"),
]
ALIAS_SPECS = [
    (WEIGHTED_MODULE, WEIGHT_NAMESPACE + ".basisTerm"),
    (PROJECTION_MODULE, WEIGHT_NAMESPACE + ".holSpectrum"),
    (MEASURE_MODULE, NAMESPACE + ".HolomorphicIndex"),
    (SIGNED_TRACE_MODULE, NAMESPACE + ".sourceTrace"),
    (SIGNED_TRACE_MODULE, NAMESPACE + ".regularMeasure"),
]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_blob(path):
    raw = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def records_by_module(records, label):
    assert isinstance(records, list), label
    result = {entry["module"]: entry for entry in records}
    assert len(result) == len(records), ("Duplicate module record", label)
    return result


def check_kernel(record, module):
    assert record["module"] == module and record["exit_code"] == 0, record
    command = record["command"]
    assert module in command and any(Path(item).name == "leanchecker" for item in command), record


def has_scoped_name(actual, scoped):
    """Allow Lean's private prefix while retaining the exact namespace."""
    return actual == scoped or actual.endswith("." + scoped)


def resolve_unique(by_name, module, scoped):
    matches = [
        name for name, entry in by_name.items()
        if entry["module"] == module and has_scoped_name(name, scoped)
    ]
    assert len(matches) == 1, ("Expected one exact scoped declaration", module, scoped, matches)
    return matches[0]


def actual_path(root, target, parent, by_name):
    path = [target]
    while path[-1] != root:
        path.append(parent[path[-1]])
    path.reverse()
    for source, dependency in zip(path, path[1:]):
        assert dependency in by_name[source]["value"], (source, dependency)
    return path


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: build_consumption.py ACCEPTED_WORKSPACE")
    w = Path(sys.argv[1]).resolve()
    closure = json.loads((w / "src/holomorphic-trace-closure.json").read_text())
    edges = json.loads((w / "src/holomorphic-trace-project-edges.json").read_text())
    by_name = {entry["declaration"]: entry for entry in edges}
    assert len(by_name) == len(edges), "Duplicate project declarations in audit edges"

    root = closure["root"]
    assert root.startswith("_private." + APPLICATION_MODULE + "."), root
    assert has_scoped_name(root, APPLICATION_DECLARATION), root
    assert root in by_name, "Scoped application is missing from project edges"
    assert by_name[root]["module"] == APPLICATION_MODULE, by_name[root]
    assert closure["unresolved"] == [], closure["unresolved"]
    assert set(closure["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert closure["direct_root_count"] == 6, closure["direct_root_count"]
    assert closure["consumption_edge_kind"] == "project_value_only"

    production_roots = [
        resolve_unique(by_name, PRODUCTION_MODULE, NAMESPACE + "." + short)
        for short in REQUIRED_SHORT
    ]
    definitions = [
        resolve_unique(by_name, PRODUCTION_MODULE, NAMESPACE + "." + short)
        for short in DEFINITION_SHORT
    ]
    accepted = [resolve_unique(by_name, module, scoped) for module, scoped in ACCEPTED_SPECS]
    assert closure["new_definitions_consumed"] == definitions
    assert closure["accepted_suppliers_consumed"] == accepted
    required = production_roots + definitions + accepted
    assert len(required) == 18 and len(set(required)) == 18

    # Independently reconstruct project value-only paths. Alias observation
    # records below are deliberately not inserted into this graph or queue.
    seen = {root}
    parent = {}
    queue = deque([root])
    while queue:
        name = queue.popleft()
        for dependency in by_name.get(name, {}).get("value", []):
            if dependency not in seen:
                seen.add(dependency)
                parent[dependency] = name
                queue.append(dependency)
    paths = {}
    for name in required:
        assert name in seen, "Missing actual value path (type-only is insufficient): " + name
        paths[name] = actual_path(root, name, parent, by_name)
    assert closure["project_value_reachable_constants"] == len(seen), (
        closure["project_value_reachable_constants"], len(seen)
    )

    direct = []
    aliases_in_log = []
    for line in (w / "logs/audit-holomorphic-trace.log").read_text().splitlines():
        if line.startswith("{"):
            item = json.loads(line)
            if "root" in item and "direct_value" in item:
                assert "direct_type" in item, item
                direct.append(item)
        elif line.startswith("ALIAS "):
            aliases_in_log.append(json.loads(line[len("ALIAS "):]))
    expected_direct = set(production_roots + [root])
    assert len(direct) == 6, ("Expected five production roots plus one private application", len(direct))
    assert {item["root"] for item in direct} == expected_direct
    for item in direct:
        edge = by_name[item["root"]]
        assert item["direct_type"] == edge["type"], item["root"]
        assert item["direct_value"] == edge["value"], item["root"]

    aliases = closure["definitional_alias_observations"]
    assert aliases == aliases_in_log
    assert len(aliases) == len(ALIAS_SPECS) == 5
    alias_observations = []
    alias_value_paths = {}
    for module, scoped in ALIAS_SPECS:
        matches = [
            entry for entry in aliases
            if entry["module"] == module and has_scoped_name(entry["declaration"], scoped)
        ]
        assert len(matches) == 1, (module, scoped, matches)
        item = matches[0]
        name = item["declaration"]
        present = name in by_name
        value_reachable = name in seen
        assert item["in_type_and_value_closure"] == present, item
        assert item["project_value_reachable"] == value_reachable, item
        if present:
            assert item["direct_type"] == by_name[name]["type"], name
            assert item["direct_value"] == by_name[name]["value"], name
        if value_reachable:
            alias_value_paths[name] = actual_path(root, name, parent, by_name)
            status = "actual_project_value_path"
        elif present:
            status = "combined_closure_only_no_value_path"
        else:
            status = "absent_from_root_closure_no_value_path"
        alias_observations.append({
            **item,
            "scoped_name": scoped,
            "status": status,
            "required_non_inlined_value_path": False,
            "definitional_unfolding_inferred_from_absence": False,
        })

    # Distinguish three reuse roles. Four original source modules are compiled
    # strictly in this increment; 26 historical modules are copied and checked
    # independently by leanchecker; the remaining required suppliers come from
    # the accepted parent. Historical cache is never relabelled current strict.
    setup = json.loads((w / "setup-record.json").read_text())
    assert setup["baseline_commit"] == BASE_COMMIT
    assert setup["base"] == BUILD_WORKSPACE and setup["parent"] == PARENT_CACHE
    assert setup["parent_lean_path_sha256"] == PARENT_LEAN_PATH_SHA256
    assert setup["restored_source_count"] == 4
    assert setup["selected_historical_cache_count"] == 26
    assert setup["old_sources_modified"] is False
    assert {"ImbalancedChen." + name: blob for name, blob in
            setup["restored_source_git_blobs"].items()} == RESTORED_BLOBS
    parent_workspace = Path(PARENT_CACHE)
    assert sha256(parent_workspace / "lean-path.txt") == PARENT_LEAN_PATH_SHA256
    assert sha256(parent_workspace / PARENT_ARCHIVE) == PARENT_ARCHIVE_SHA256

    recovery_path = w / "CACHE_RECOVERY_BINDINGS.json"
    recovery = json.loads(recovery_path.read_text())
    selected = records_by_module(recovery["selected"], "selected historical cache")
    assert recovery["selected_count"] == len(selected) == 26
    assert recovery["missing"] == [] and recovery["nonmatching_count"] == 0
    historical = records_by_module(
        json.loads((w / "historical-cache-records.json").read_text()), "copied historical cache")
    assert set(historical) == set(selected)
    assert not (set(selected) & set(RESTORED_BLOBS))
    strict_modules = set(RESTORED_BLOBS) | {PRODUCTION_MODULE, APPLICATION_MODULE}
    compiles = records_by_module(
        json.loads((w / "compile-records.json").read_text()), "current strict compiles")
    kernels = records_by_module(
        json.loads((w / "kernel-records.json").read_text()), "current strict kernels")
    cache_kernels = records_by_module(
        json.loads((w / "cache-kernel-records.json").read_text()), "historical cache kernels")
    assert set(compiles) == set(kernels) == strict_modules
    assert set(cache_kernels) == set(selected)
    assert not (set(compiles) & set(selected)), "Historical objects were silently rebuilt"

    reused_sources = []
    objects = []
    strict_objects = []
    for module in sorted(strict_modules):
        rec = compiles[module]
        assert rec["exit_code"] == 0, rec
        assert "-DElab.async=false" in rec["command"], rec
        assert "-DwarningAsError=true" in rec["command"], rec
        check_kernel(kernels[module], module)
        rel = module.replace(".", "/")
        source = w / "src" / (rel + ".lean")
        obj = w / "lib" / (rel + ".olean")
        ilean = obj.with_suffix(".ilean")
        assert source.is_file() and obj.is_file() and ilean.is_file(), module
        assert not obj.is_symlink() and not ilean.is_symlink(), module
        source_hash, blob, object_hash = sha256(source), source_blob(source), sha256(obj)
        assert source_hash == rec["source_sha256"], (module, "strict source changed")
        assert object_hash == rec["object_sha256"], (module, "strict object changed")
        if module in RESTORED_BLOBS:
            assert blob == RESTORED_BLOBS[module], (module, "original bytes changed", blob)
            role = "unchanged_source_restoration"
        elif module == PRODUCTION_MODULE:
            role = "new_production"
        else:
            role = "new_private_acceptance_only"
        item = {
            "module": module, "role": role,
            "git_blob": blob, "source_sha256": source_hash,
            "repo_path": REPO_PREFIX + module.rsplit(".", 1)[-1] + ".lean"
                if module in RESTORED_BLOBS else None,
            "source": str(source), "path": str(obj), "resolved": str(obj.resolve()),
            "expected_object_sha256": rec["object_sha256"], "sha256": object_hash,
            "object_hash_matches_expected": True,
            "strict_compiled_this_increment": True,
            "independent_kernel_record": kernels[module],
            "rebuilt": module in RESTORED_BLOBS,
            "objects": [
                {"file": str(path.relative_to(w)), "sha256": sha256(path),
                 "size": path.stat().st_size} for path in (obj, ilean)
            ],
        }
        strict_objects.append(item)
        if module in RESTORED_BLOBS:
            item["import_relationship"] = "direct" if module in DIRECT_PROJECT_IMPORTS else "transitive"
            item["restoration_is_new_mathematics"] = False
            reused_sources.append(item)
            objects.append(item)

    historical_object_count = 0
    for module in sorted(selected):
        rec, expected = historical[module], selected[module]
        for key in ("source", "source_git_blob", "source_sha256", "object", "object_sha256"):
            assert rec[key] == expected[key], (module, key)
        assert re.fullmatch(r"[0-9a-f]{40}", expected["source_git_blob"]), module
        assert re.fullmatch(r"[0-9a-f]{64}", expected["source_sha256"]), module
        assert re.fullmatch(r"[0-9a-f]{64}", expected["object_sha256"]), module
        rel = module.replace(".", "/")
        source = w / "src" / (rel + ".lean")
        assert rec["copied_source"] == str(source.relative_to(w)), rec
        assert sha256(source) == expected["source_sha256"], module
        assert source_blob(source) == expected["source_git_blob"], module
        expected_files = {entry["file"]: entry for entry in rec["objects"]}
        assert len(expected_files) == len(rec["objects"]), module
        olean_rel = "lib/" + rel + ".olean"
        assert olean_rel in expected_files, module
        assert set(expected_files) <= {olean_rel, "lib/" + rel + ".ilean"}, module
        for file, record in expected_files.items():
            path = w / file
            assert path.is_file() and not path.is_symlink(), (module, file)
            assert sha256(path) == record["sha256"], (module, file)
            assert path.stat().st_size == record["size"], (module, file)
        obj = w / olean_rel
        object_hash = sha256(obj)
        assert object_hash == expected["object_sha256"], module
        check_kernel(cache_kernels[module], module)
        historical_object_count += len(expected_files)
        item = {
            "module": module, "role": "historical_cache_reuse",
            "git_blob": expected["source_git_blob"],
            "source_sha256": expected["source_sha256"],
            "repo_path": REPO_PREFIX + module.rsplit(".", 1)[-1] + ".lean",
            "source": str(source), "historical_source": expected["source"],
            "historical_object": expected["object"],
            "path": str(obj), "resolved": str(obj.resolve()),
            "expected_object_sha256": expected["object_sha256"], "sha256": object_hash,
            "object_hash_matches_expected": True,
            "import_relationship": "direct" if module in DIRECT_PROJECT_IMPORTS else "transitive",
            "strict_compiled_this_increment": False, "rebuilt": False,
            "independent_kernel_record": cache_kernels[module],
            "restoration_is_new_mathematics": False,
            "objects": rec["objects"],
            "source_identity_provenance": "CACHE_RECOVERY_BINDINGS.json",
        }
        reused_sources.append(item)
        objects.append(item)
    assert historical_object_count == setup["selected_historical_cache_objects"]

    # Parent source bindings are the actual accepted receipts. The canonical
    # H-measure module was new in that parent; its accepted manifest supplies
    # its source/object pair. Other required parent suppliers use the parent's
    # already verified reuse metadata. Only their current use is cached_accepted.
    parent_metadata_path = parent_workspace / "reuse-source-metadata.json"
    parent_manifest_path = parent_workspace / "source-object-manifest.json"
    assert sha256(parent_metadata_path) == PARENT_REUSE_METADATA_SHA256
    assert sha256(parent_manifest_path) == PARENT_MANIFEST_SHA256
    parent_metadata = records_by_module(json.loads(parent_metadata_path.read_text()), "parent metadata")
    parent_manifest = json.loads(parent_manifest_path.read_text())
    parent_new = records_by_module(parent_manifest["modules"], "parent manifest modules")
    required_cache_modules = (DIRECT_PROJECT_IMPORTS |
        {module for module, _ in ACCEPTED_SPECS} | {module for module, _ in ALIAS_SPECS})
    parent_modules = required_cache_modules - set(RESTORED_BLOBS) - set(selected)
    assert parent_modules == {MEASURE_MODULE, PETERSSON_MODULE, CUSP_FRAMES_MODULE,
                              FRAME_MODULE, SIGNED_TRACE_MODULE}
    for module in sorted(parent_modules):
        if module in parent_metadata:
            entry = dict(parent_metadata[module])
            assert entry["role"] == "cached_accepted" and entry["rebuilt"] is False, entry
            provenance = "parent reuse-source-metadata.json"
            parent_role = entry["role"]
        else:
            rec = parent_new[module]
            expected_rel = "lib/" + module.replace(".", "/") + ".olean"
            expected = [entry for entry in rec["objects"] if entry["file"] == expected_rel]
            assert len(expected) == 1, module
            assert rec["compile_record"]["exit_code"] == rec["kernel_record"]["exit_code"] == 0
            assert rec["compile_record"]["source_sha256"] == rec["source_sha256"]
            assert rec["compile_record"]["object_sha256"] == expected[0]["sha256"]
            entry = {
                "module": module, "git_blob": rec["source_git_blob"],
                "source_sha256": rec["source_sha256"],
                "repo_path": REPO_PREFIX + module.rsplit(".", 1)[-1] + ".lean",
                "expected_object_sha256": expected[0]["sha256"],
            }
            provenance = "parent source-object-manifest.json"
            parent_role = rec["role"]
        for key, size in (("git_blob", 40), ("source_sha256", 64), ("expected_object_sha256", 64)):
            assert re.fullmatch(r"[0-9a-f]{" + str(size) + r"}", entry[key]), (module, key)
        obj = w / "lib" / (module.replace(".", "/") + ".olean")
        assert obj.is_file(), str(obj)
        object_hash = sha256(obj)
        assert object_hash == entry["expected_object_sha256"], (module, object_hash)
        item = {
            **entry, "role": "cached_accepted", "parent_original_role": parent_role,
            "import_relationship": "direct" if module in DIRECT_PROJECT_IMPORTS else "transitive",
            "source_object_provenance": provenance,
            "path": str(obj), "resolved": str(obj.resolve()), "sha256": object_hash,
            "object_hash_matches_expected": True,
            "strict_compiled_this_increment": False, "rebuilt": False,
            "independent_kernel_provenance": "accepted parent validation",
        }
        reused_sources.append(item)
        objects.append(item)
    modules = [entry["module"] for entry in reused_sources]
    assert len(modules) == len(set(modules)) == 35
    assert required_cache_modules <= set(modules)
    assert {entry["module"] for entry in reused_sources
            if entry["role"] == "unchanged_source_restoration"} == set(RESTORED_BLOBS)
    assert {entry["module"] for entry in reused_sources
            if entry["role"] == "historical_cache_reuse"} == set(selected)
    assert {entry["module"] for entry in reused_sources
            if entry["role"] == "cached_accepted"} == parent_modules

    report = {
        "root": root,
        "scoped_application_module": APPLICATION_MODULE,
        "scoped_application_declaration": APPLICATION_DECLARATION,
        "all_required_roots_consumed": True,
        "path_edge_kind": "value_only",
        "required_production_helper_roots": production_roots,
        "actual_holomorphic_definitions_consumed_by_value": definitions,
        "accepted_suppliers_consumed_by_value": accepted,
        "actual_value_paths": paths,
        "optional_alias_value_paths": alias_value_paths,
        "definitional_alias_observations": alias_observations,
        "direct_roots": direct,
        "transitive_type_and_value_closure": closure,
        "new_production_modules": 1,
        "new_private_acceptance_modules": 1,
        "unchanged_source_restoration_modules": sorted(RESTORED_BLOBS),
        "unchanged_source_restoration_count": 4,
        "old_dependency_rebuild_count": 4,
        "historical_cache_modules": sorted(selected),
        "historical_cache_module_count": 26,
        "historical_cache_object_count": historical_object_count,
        "historical_cache_strict_compile_count_this_increment": 0,
        "historical_cache_independent_kernel_count": 26,
        "cached_parent_suppliers": sorted(parent_modules),
        "cached_parent_suppliers_rebuilt": False,
        "strict_module_count": 6,
        "strict_module_independent_kernel_count": 6,
        "restoration_is_new_mathematics": False,
        "new_verified_manuscript_ancestors_added": 1,
        "closed_manuscript_component": (
            "Same canonical H printed/native atom normalization and original full-label "
            "holSpectrum sum, including the original negative zero branch"
        ),
        "original_eight_field_contract_unchanged": True,
        "registered_classical_inputs_remain_explicit": [
            "Original Maass weighted-norm summability",
            "Native continuous integrability at every original cusp class",
            "Original full native geometric trace equality with its Maass and continuous terms",
        ],
        "canonical_H_trace_sum_binding_closed": True,
        "remaining_global_M_H_binding": (
            "Complete classical H instances, the remaining full native trace input, "
            "the Maass component and final uniform CR absorption remain open. "
            "The private original sourceTrace application keeps those inputs explicit."
        ),
        "complete_H_classical_instance_closed": False,
        "complete_H_component_closed": False,
        "full_trace_binding_closed": False,
        "maass_packet_closed": False,
        "uniform_CR_closed": False,
        "complete_S03_regularPacket_closed": False,
        "new_external_hypotheses": [],
        "full_F041_F043_hUpper_S1_closures_added": 0,
        "numerical_coverage_added": 0,
    }
    bindings = {
        "base_commit": BASE_COMMIT,
        "build_workspace": BUILD_WORKSPACE,
        "inspected_workspace": str(w),
        "direct_project_import_sources": [
            entry for entry in reused_sources if entry["module"] in DIRECT_PROJECT_IMPORTS
        ],
        "reused_project_source_bindings": reused_sources,
        "required_consumed_cache_modules": sorted(required_cache_modules),
        "parent_commit": PARENT_COMMIT,
        "parent_cache": PARENT_CACHE,
        "parent_archive": PARENT_ARCHIVE,
        "parent_archive_sha256": PARENT_ARCHIVE_SHA256,
        "parent_lean_path_sha256": PARENT_LEAN_PATH_SHA256,
        "parent_reuse_metadata_sha256": PARENT_REUSE_METADATA_SHA256,
        "parent_source_object_manifest_sha256": PARENT_MANIFEST_SHA256,
        "cached_accepted_modules": sorted(parent_modules),
        "cached_accepted_count": len(parent_modules),
        "cached_accepted_imports_rebuilt": False,
        "unchanged_source_restoration_modules": sorted(RESTORED_BLOBS),
        "unchanged_source_restoration_count": 4,
        "old_dependency_rebuild_count": 4,
        "historical_cache_modules": sorted(selected),
        "historical_cache_module_count": 26,
        "historical_cache_object_count": historical_object_count,
        "historical_cache_rebuilt_this_increment": False,
        "historical_cache_independent_kernel_count": 26,
        "historical_cache_recovery_bindings_sha256": sha256(recovery_path),
        "strict_module_bindings": strict_objects,
        "all_expected_object_hashes_match": True,
        "source_binding_scope": (
            "Four unchanged original source modules match their pinned Git blobs and "
            "their current strict source/object hashes. Twenty-six historical cache "
            "modules match the supplied exact current-source recovery bindings, copied "
            "source bytes, and historical object hashes, and have separate independent "
            "kernel records; none is labelled current strict compilation. Five required "
            "parent suppliers match immutable accepted parent source/object receipts "
            "and current-lib object hashes. New production/application objects have "
            "separate current strict and kernel records."
        ),
        "actual_import_objects": objects,
    }
    # Do not emit success artifacts until graph paths, aliases, source/object
    # hashes, current strict records and historical kernel records all agree.
    (w / "ROOT_CONSUMPTION.json").write_text(json.dumps(report, indent=2) + "\n")
    (w / "REUSE_SOURCE_BINDINGS.json").write_text(json.dumps(bindings, indent=2) + "\n")
    print(json.dumps({
        "root": root,
        "all_required_roots_consumed": True,
        "value_paths": len(paths),
        "production_helper_value_paths": len(production_roots),
        "actual_definition_value_paths": len(definitions),
        "accepted_supplier_value_paths": len(accepted),
        "optional_alias_value_paths": len(alias_value_paths),
        "direct_root_records": len(direct),
        "reuse_bindings": len(reused_sources),
        "all_expected_object_hashes_match": True,
        "unchanged_source_restoration_count": 4,
        "old_dependency_rebuild_count": 4,
        "historical_cache_module_count": 26,
        "historical_cache_strict_compile_count_this_increment": 0,
        "historical_cache_independent_kernel_count": 26,
        "strict_module_count": 6,
    }))


if __name__ == "__main__":
    main()
