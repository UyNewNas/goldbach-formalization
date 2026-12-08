"""Bind the checked fixed-weight full-basis application to actual value paths."""
from collections import deque
import hashlib
import json
from pathlib import Path
import re
import sys


NAMESPACE = "ImbalancedChen.Part3.ActualHolomorphicPacket20261209"
PRODUCTION_MODULE = "ImbalancedChen.Part3ActualHolomorphicPacketAssembly"
APPLICATION_MODULE = "HolomorphicAssemblyApplicationCheck"
APPLICATION_DECLARATION = NAMESPACE + ".checked_original_holomorphic_formsBasis_cut"
OLDSPACE_MODULE = "ImbalancedChen.Part3ActualHolomorphicOldspacePacket"
CACHED_ROLE = "cached_accepted"
PHASE_MODULE = "ImbalancedChen.Part3NativePeriod64Reconstruction"
BASE_COMMIT = "7398c536b088551d4242dcf77ff7e2ffcfbae1e5"
PARENT_COMMIT = "7398c536b088551d4242dcf77ff7e2ffcfbae1e5"
PARENT_CACHE = "/workspace/b-f041-holomorphic-oldspace-20261209-r1"
PARENT_ARCHIVE = "f041-holomorphic-oldspace-20261209.zip"
PARENT_ARCHIVE_SHA256 = (
    "54841cd95c6162be0a6625b7c43dd762a04ba1ea23f06a4caca427e05cc4ea1a"
)

REQUIRED_SHORT = [
    "forms_linearMap_basis_energy_eq",
    "formsBasis_packet_eq_sum_oldspaces",
    "oldspace_divisor_loss",
    "holomorphic_formsBasis_packet_le",
]
OLDSPACE_SUPPLIERS = [
    NAMESPACE + ".holomorphic_oldspace_packet_le",
    NAMESPACE + ".packetMap",
    NAMESPACE + ".printedCoeffMap",
]
ACTUAL_SUPPLIERS = [
    "ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.formsBasis",
    "ImbalancedChen.Part3.OriginalPeterssonPretrace20261112.raw",
    "ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.sieveCoeff",
    "ImbalancedChen.Part3.Gamma0ActualCuspsSourceOnly.cuspOneMatrix",
    "ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.peterssonNorm",
    "ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.sectionMap",
    "P3Period64NativeReconstructionSourceOnly.e_add",
]
ACCEPTED_SUPPLIERS = OLDSPACE_SUPPLIERS + ACTUAL_SUPPLIERS


def has_scoped_name(actual, scoped):
    """Allow Lean's private-name prefix while retaining the exact namespace."""
    return actual == scoped or actual.endswith("." + scoped)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: build_consumption.py ACCEPTED_WORKSPACE")
    w = Path(sys.argv[1]).resolve()
    closure = json.loads((w / "src/holomorphic-assembly-closure.json").read_text())
    edges = json.loads((w / "src/holomorphic-assembly-project-edges.json").read_text())
    by_name = {entry["declaration"]: entry for entry in edges}
    assert len(by_name) == len(edges), "Duplicate project declarations in audit edges"

    root = closure["root"]
    assert root.startswith("_private." + APPLICATION_MODULE + "."), root
    assert has_scoped_name(root, APPLICATION_DECLARATION), root
    assert root in by_name, "Scoped application is missing from project edges"
    assert by_name[root]["module"] == APPLICATION_MODULE, by_name[root]
    assert closure["unresolved"] == [], closure["unresolved"]
    assert set(closure["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert closure["direct_root_count"] == 5, closure["direct_root_count"]
    assert closure["consumption_edge_kind"] == "project_value_only"
    assert closure["accepted_suppliers_consumed"] == ACCEPTED_SUPPLIERS, (
        closure["accepted_suppliers_consumed"]
    )

    production_roots = []
    for short in REQUIRED_SHORT:
        scoped = NAMESPACE + "." + short
        matches = [
            name for name, entry in by_name.items()
            if entry["module"] == PRODUCTION_MODULE and has_scoped_name(name, scoped)
        ]
        assert len(matches) == 1, (scoped, matches)
        production_roots.append(matches[0])
    required = production_roots + ACCEPTED_SUPPLIERS
    assert len(required) == 14 and len(set(required)) == 14
    for name in required:
        assert name in by_name, "Required supplier has no audited project declaration: " + name
    for name in OLDSPACE_SUPPLIERS:
        assert by_name[name]["module"] == OLDSPACE_MODULE, by_name[name]

    # Independently reconstruct paths from project proof values only. Types and
    # an appearance anywhere in the full closure cannot establish consumption.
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
        path = [name]
        while path[-1] != root:
            path.append(parent[path[-1]])
        path.reverse()
        for source, target in zip(path, path[1:]):
            assert target in by_name[source]["value"], (source, target)
        paths[name] = path
    assert closure["project_value_reachable_constants"] == len(seen), (
        closure["project_value_reachable_constants"], len(seen)
    )

    direct = []
    for line in (w / "logs/audit-holomorphic-assembly.log").read_text().splitlines():
        if line.startswith("{"):
            item = json.loads(line)
            if "root" in item and "direct_value" in item:
                assert "direct_type" in item, item
                direct.append(item)
    expected_direct = set(production_roots + [root])
    assert len(direct) == 5, ("Expected four new roots plus one private root", len(direct))
    assert {item["root"] for item in direct} == expected_direct
    for item in direct:
        edge = by_name[item["root"]]
        assert item["direct_type"] == edge["type"], item["root"]
        assert item["direct_value"] == edge["value"], item["root"]

    metadata = json.loads((w / "reuse-source-metadata.json").read_text())
    assert isinstance(metadata, list)
    modules = [entry["module"] for entry in metadata]
    assert len(modules) == len(set(modules)), "Duplicate source-binding modules"
    assert PRODUCTION_MODULE not in modules and APPLICATION_MODULE not in modules, (
        "New modules do not belong to cached-accepted source metadata", modules
    )
    objects = []
    for entry in metadata:
        for key in ("module", "git_blob", "source_sha256", "repo_path", "role"):
            assert isinstance(entry.get(key), str) and entry[key], (key, entry)
        assert re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"]), entry
        assert re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"]), entry
        assert entry["role"] == CACHED_ROLE, (
            "This increment must reuse accepted imports without rebuilding", entry
        )
        assert entry.get("rebuilt") is False, entry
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
            "path": str(path),
            "resolved": str(path.resolve()),
            "sha256": actual_hash,
            "rebuilt": False,
        })
    for module in (OLDSPACE_MODULE, PHASE_MODULE):
        entries = [entry for entry in objects if entry["module"] == module]
        assert len(entries) == 1, ("Required accepted cache binding", module, entries)
        assert entries[0]["rebuilt"] is False, module

    report = {
        "root": root,
        "scoped_application_module": APPLICATION_MODULE,
        "scoped_application_declaration": APPLICATION_DECLARATION,
        "all_required_roots_consumed": True,
        "path_edge_kind": "value_only",
        "required_production_helper_roots": production_roots,
        "reused_oldspace_suppliers_consumed_by_value": OLDSPACE_SUPPLIERS,
        "accepted_actual_suppliers_consumed_by_value": ACTUAL_SUPPLIERS,
        "accepted_suppliers_consumed_by_value": ACCEPTED_SUPPLIERS,
        "actual_value_paths": paths,
        "direct_roots": direct,
        "transitive_type_and_value_closure": closure,
        "new_production_modules": 1,
        "new_private_acceptance_modules": 1,
        "unchanged_source_restoration_modules": [],
        "unchanged_source_restoration_count": 0,
        "unchanged_imports_rebuilt": False,
        "new_verified_manuscript_ancestors_added": 1,
        "closed_manuscript_component": (
            "S03 actual fixed-weight complete Petersson-basis packet assembly"
        ),
        "original_eight_field_contract_unchanged": True,
        "registered_classical_inputs_remain_explicit": [
            "Orthogonality and full span of the actual oldspace basis vectors",
            "Actual normalized dilations and their basis expansion",
            "Original coefficient, divisor-count and Hecke-factor bounds",
            "Original phased ABL relation on the actual sieveCoeff rows",
        ],
        "remaining_global_M_H_binding": (
            "Original H measure/height/row identification, aggregation over all "
            "weights, the Maass component, actual classical input instantiation "
            "and final uniform CR absorption remain open."
        ),
        "complete_H_component_closed": False,
        "complete_S03_regularPacket_closed": False,
        "new_external_hypotheses": [],
        "full_F041_F043_hUpper_S1_closures_added": 0,
        "numerical_coverage_added": 0,
    }
    bindings = {
        "base_commit": BASE_COMMIT,
        "direct_project_import_sources": [
            entry for entry in metadata if entry["import_relationship"] == "direct"
        ],
        "reused_project_source_bindings": metadata,
        "parent_commit": PARENT_COMMIT,
        "parent_cache": PARENT_CACHE,
        "parent_archive": PARENT_ARCHIVE,
        "parent_archive_sha256": PARENT_ARCHIVE_SHA256,
        "cached_accepted_modules": modules,
        "cached_accepted_count": len(modules),
        "unchanged_imports_rebuilt": False,
        "unchanged_source_restoration_modules": [],
        "unchanged_source_restoration_count": 0,
        "transitive_phase_supplier_cache_only": True,
        "source_binding_scope": (
            "Pinned source metadata and actual current-lib object hashes. Every "
            "entry has role cached_accepted and rebuilt=false. This increment "
            "rebuilds no accepted import; both the oldspace packet supplier and "
            "the transitive phase supplier reuse the accepted parent cache."
        ),
        "actual_import_objects": objects,
    }
    # All value-path and cached-object assertions precede either success artifact.
    (w / "ROOT_CONSUMPTION.json").write_text(json.dumps(report, indent=2) + "\n")
    (w / "REUSE_SOURCE_BINDINGS.json").write_text(json.dumps(bindings, indent=2) + "\n")
    print(json.dumps({
        "root": root,
        "all_required_roots_consumed": True,
        "value_paths": len(paths),
        "production_helper_value_paths": len(production_roots),
        "oldspace_supplier_value_paths": len(OLDSPACE_SUPPLIERS),
        "actual_supplier_value_paths": len(ACTUAL_SUPPLIERS),
        "direct_root_records": len(direct),
        "reuse_bindings": len(metadata),
        "unchanged_source_restoration_count": 0,
        "unchanged_imports_rebuilt": False,
    }))


if __name__ == "__main__":
    main()
