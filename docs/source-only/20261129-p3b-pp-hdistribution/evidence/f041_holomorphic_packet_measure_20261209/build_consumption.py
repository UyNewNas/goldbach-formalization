"""Bind the original H atomic-measure application to actual proof-value paths."""
from collections import deque
import hashlib
import json
from pathlib import Path
import re
import sys


NAMESPACE = "ImbalancedChen.Part3.M001.F041Drappeau20261203"
PACKET_NAMESPACE = "ImbalancedChen.Part3.ActualHolomorphicPacket20261209"
PRODUCTION_MODULE = "ImbalancedChen.Part3ActualHolomorphicPacketMeasure"
APPLICATION_MODULE = "HolomorphicMeasureApplicationCheck"
APPLICATION_DECLARATION = NAMESPACE + ".checked_original_holomorphic_measure_packet"
ASSEMBLY_MODULE = "ImbalancedChen.Part3ActualHolomorphicPacketAssembly"
OLDSPACE_MODULE = "ImbalancedChen.Part3ActualHolomorphicOldspacePacket"
CONTINUOUS_MODULE = "ImbalancedChen.P3BM001ActualContinuousPacket"
PETERSSON_MODULE = "ImbalancedChen.Part3OriginalHolomorphicPeterssonSpace"
CUSP_FRAMES_MODULE = "ImbalancedChen.Part3OriginalHolomorphicCuspFrames"
PHASE_MODULE = "ImbalancedChen.Part3NativePeriod64Reconstruction"
FRAME_MODULE = "ImbalancedChen.Part3OriginalPoincareFrame"
SIGNED_TRACE_MODULE = "ImbalancedChen.P3BM001ActualSquareE2W4DrappeauSignedTrace"
CLASSICAL_MODULE = "ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn"
CACHED_ROLE = "cached_accepted"
BASE_COMMIT = "664bea4ff50795021dd9a25bc450833a406ba07b"
PARENT_COMMIT = "664bea4ff50795021dd9a25bc450833a406ba07b"
BUILD_WORKSPACE = "/workspace/b-f041-holomorphic-measure-20261209-r1"
PARENT_CACHE = "/workspace/b-f041-holomorphic-assembly-20261209-r1"
PARENT_ARCHIVE = "f041-holomorphic-assembly-20261209.zip"
PARENT_ARCHIVE_SHA256 = (
    "a2463bbc0948811d8879478669391684e44b965870f204993b2c77574bbd348d"
)
DIRECT_PROJECT_IMPORTS = {ASSEMBLY_MODULE, CONTINUOUS_MODULE}

REQUIRED_SHORT = [
    "holomorphic_cut_integral",
    "holomorphic_row_positive",
    "holomorphic_positive_packet",
    "holomorphic_negative_packet",
    "holomorphic_negative_integral",
    "holomorphic_packet_integral_le",
]
DEFINITION_SHORT = [
    "holomorphicWeights",
    "holomorphicWeight",
    "holomorphicRow",
    "holomorphicMeasure",
]
# Module and full scoped name jointly identify private declarations. No private
# numeric discriminator is guessed, and no type edge participates in a path.
ACCEPTED_SPECS = [
    (ASSEMBLY_MODULE, PACKET_NAMESPACE + ".holomorphic_formsBasis_packet_le"),
    (OLDSPACE_MODULE, PACKET_NAMESPACE + ".holomorphic_oldspace_packet_le"),
    (OLDSPACE_MODULE, PACKET_NAMESPACE + ".packetMap"),
    (OLDSPACE_MODULE, PACKET_NAMESPACE + ".printedCoeffMap"),
    (PETERSSON_MODULE, "ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.formsBasis"),
    (CUSP_FRAMES_MODULE, "ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.sieveCoeff"),
    (PETERSSON_MODULE, "ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.peterssonNorm"),
    (PETERSSON_MODULE, "ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.sectionMap"),
    (PHASE_MODULE, "P3Period64NativeReconstructionSourceOnly.e_add"),
    (FRAME_MODULE, "ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110.originalFrame"),
    (SIGNED_TRACE_MODULE, NAMESPACE + ".row"),
    (CLASSICAL_MODULE, NAMESPACE + ".regularHeight"),
    (CLASSICAL_MODULE, NAMESPACE + ".dephase"),
]
ALIAS_SPECS = [
    (PRODUCTION_MODULE, NAMESPACE + ".HolomorphicIndex"),
    (CLASSICAL_MODULE, NAMESPACE + ".signedRow"),
]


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
    closure = json.loads((w / "src/holomorphic-measure-closure.json").read_text())
    edges = json.loads((w / "src/holomorphic-measure-project-edges.json").read_text())
    by_name = {entry["declaration"]: entry for entry in edges}
    assert len(by_name) == len(edges), "Duplicate project declarations in audit edges"

    root = closure["root"]
    assert root.startswith("_private." + APPLICATION_MODULE + "."), root
    assert has_scoped_name(root, APPLICATION_DECLARATION), root
    assert root in by_name, "Scoped application is missing from project edges"
    assert by_name[root]["module"] == APPLICATION_MODULE, by_name[root]
    assert closure["unresolved"] == [], closure["unresolved"]
    assert set(closure["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert closure["direct_root_count"] == 7, closure["direct_root_count"]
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
    assert len(required) == 23 and len(set(required)) == 23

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
    for line in (w / "logs/audit-holomorphic-measure.log").read_text().splitlines():
        if line.startswith("{"):
            item = json.loads(line)
            if "root" in item and "direct_value" in item:
                assert "direct_type" in item, item
                direct.append(item)
        elif line.startswith("ALIAS "):
            aliases_in_log.append(json.loads(line[len("ALIAS "):]))
    expected_direct = set(production_roots + [root])
    assert len(direct) == 7, ("Expected six production roots plus one private application", len(direct))
    assert {item["root"] for item in direct} == expected_direct
    for item in direct:
        edge = by_name[item["root"]]
        assert item["direct_type"] == edge["type"], item["root"]
        assert item["direct_value"] == edge["value"], item["root"]

    aliases = closure["definitional_alias_observations"]
    assert aliases == aliases_in_log
    assert len(aliases) == len(ALIAS_SPECS) == 2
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

    metadata = json.loads((w / "reuse-source-metadata.json").read_text())
    assert isinstance(metadata, list)
    modules = [entry["module"] for entry in metadata]
    assert len(modules) == len(set(modules)), "Duplicate source-binding modules"
    assert PRODUCTION_MODULE not in modules and APPLICATION_MODULE not in modules, (
        "New modules do not belong to cached-accepted source metadata", modules
    )
    required_cache_modules = DIRECT_PROJECT_IMPORTS | {module for module, _ in ACCEPTED_SPECS}
    assert required_cache_modules <= set(modules), (
        "Missing source/object binding for consumed accepted modules",
        sorted(required_cache_modules - set(modules)),
    )
    objects = []
    for entry in metadata:
        for key in ("module", "git_blob", "source_sha256", "repo_path", "role", "expected_object_sha256"):
            assert isinstance(entry.get(key), str) and entry[key], (key, entry)
        assert re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"]), entry
        assert re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"]), entry
        assert re.fullmatch(r"[0-9a-f]{64}", entry["expected_object_sha256"]), entry
        assert entry["role"] == CACHED_ROLE, (
            "This increment must reuse accepted imports without rebuilding", entry
        )
        assert entry.get("rebuilt") is False, entry
        relationship = "direct" if entry["module"] in DIRECT_PROJECT_IMPORTS else "transitive"
        if "import_relationship" in entry:
            assert entry["import_relationship"] == relationship, entry
        path = w / "lib" / (entry["module"].replace(".", "/") + ".olean")
        assert path.is_file(), str(path)
        actual_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        assert actual_hash == entry["expected_object_sha256"], (entry, actual_hash)
        objects.append({
            "module": entry["module"],
            "role": entry["role"],
            "git_blob": entry["git_blob"],
            "source_sha256": entry["source_sha256"],
            "repo_path": entry["repo_path"],
            "import_relationship": relationship,
            "path": str(path),
            "resolved": str(path.resolve()),
            "expected_object_sha256": entry["expected_object_sha256"],
            "sha256": actual_hash,
            "object_hash_matches_expected": True,
            "rebuilt": False,
        })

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
        "unchanged_source_restoration_modules": [],
        "unchanged_source_restoration_count": 0,
        "old_dependency_rebuild_count": 0,
        "unchanged_imports_rebuilt": False,
        "new_verified_manuscript_ancestors_added": 1,
        "closed_manuscript_component": (
            "Original H truncated atomic-measure packet assembly on the actual full Petersson bases"
        ),
        "original_eight_field_contract_unchanged": True,
        "registered_classical_inputs_remain_explicit": [
            "Orthogonality and full span of the actual oldspace vectors at every weight",
            "Actual normalized dilations, basis expansion and original coefficient bounds",
            "Original divisor-count and holomorphic Hecke-factor bounds",
            "Original phased coprime ABL relation on the actual sieveCoeff rows",
        ],
        "remaining_global_M_H_binding": (
            "Uniform actual classical input instances, identification with the original "
            "full trace, the Maass component and final uniform CR absorption remain open. "
            "This increment derives the canonical H row/height/atomic-cutoff assembly."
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
            entry for entry in metadata if entry["module"] in DIRECT_PROJECT_IMPORTS
        ],
        "reused_project_source_bindings": metadata,
        "required_consumed_cache_modules": sorted(required_cache_modules),
        "parent_commit": PARENT_COMMIT,
        "parent_cache": PARENT_CACHE,
        "parent_archive": PARENT_ARCHIVE,
        "parent_archive_sha256": PARENT_ARCHIVE_SHA256,
        "cached_accepted_modules": modules,
        "cached_accepted_count": len(modules),
        "all_expected_object_hashes_match": True,
        "unchanged_imports_rebuilt": False,
        "unchanged_source_restoration_modules": [],
        "unchanged_source_restoration_count": 0,
        "old_dependency_rebuild_count": 0,
        "transitive_phase_supplier_cache_only": True,
        "source_binding_scope": (
            "Pinned source metadata and actual current-lib object hashes compared "
            "with every expected_object_sha256. All entries have role cached_accepted "
            "and rebuilt=false. No accepted import is rebuilt or copied into the "
            "new-module payload. Direct imports are distinguished from transitive suppliers."
        ),
        "actual_import_objects": objects,
    }
    # All value paths, alias distinctions and expected-object hash comparisons
    # are checked before either success artifact is written.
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
        "reuse_bindings": len(metadata),
        "all_expected_object_hashes_match": True,
        "unchanged_source_restoration_count": 0,
        "old_dependency_rebuild_count": 0,
    }))


if __name__ == "__main__":
    main()
