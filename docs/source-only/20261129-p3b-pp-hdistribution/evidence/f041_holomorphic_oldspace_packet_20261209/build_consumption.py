"""Bind the checked, scoped holomorphic oldspace application to actual value paths."""
from collections import deque
import hashlib
import json
from pathlib import Path
import re
import sys


NAMESPACE = "ImbalancedChen.Part3.ActualHolomorphicPacket20261209"
PRODUCTION_MODULE = "ImbalancedChen.Part3ActualHolomorphicOldspacePacket"
APPLICATION_MODULE = "HolomorphicOldspaceApplicationCheck"
APPLICATION_DECLARATION = NAMESPACE + ".checked_original_holomorphic_oldspace_cut"
RESTORATION_ROLE = "unchanged_source_restoration"
PHASE_MODULE = "ImbalancedChen.Part3NativePeriod64Reconstruction"
BASE_COMMIT = "c79d26d39a0b73715012d394761365549ebc8a7f"
PARENT_COMMIT = "65b04d3f9cbd0ac8997a727aa02c3b760a91864b"
PARENT_CACHE = "/workspace/b-f041-continuous-packet-20261208-r1"
PARENT_ARCHIVE = "f041-continuous-packet-20261208.zip"
PARENT_ARCHIVE_SHA256 = (
    "302c11e50b2543385c7c51eeaf72e47e5c3d726c597db37753493f15fdd01eab"
)

REQUIRED_SHORT = [
    "printedCoeffMap",
    "printedCoeffMap_apply",
    "packetMap",
    "packetMap_apply",
    "finite_complex_cauchy",
    "finite_cauchy_parseval_packet",
    "original_dephase_cancel",
    "packetMap_of_original_abl",
    "holomorphic_oldspace_packet_le",
]
ACCEPTED_SUPPLIERS = [
    "ImbalancedChen.Part3.OriginalPeterssonPretrace20261112.raw",
    "ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.sieveCoeff",
    "ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.frameForm",
    "ImbalancedChen.Part3.Gamma0ActualCuspsSourceOnly.cuspOneMatrix",
    "ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.peterssonNorm",
    "ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112.sectionMap",
    "P3Period64NativeReconstructionSourceOnly.e_add",
]


def has_scoped_name(actual, scoped):
    """Allow Lean's private-name prefix while retaining the exact namespace."""
    return actual == scoped or actual.endswith("." + scoped)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: build_consumption.py ACCEPTED_WORKSPACE")
    w = Path(sys.argv[1]).resolve()
    closure = json.loads((w / "src/holomorphic-oldspace-closure.json").read_text())
    edges = json.loads((w / "src/holomorphic-oldspace-project-edges.json").read_text())
    by_name = {entry["declaration"]: entry for entry in edges}
    assert len(by_name) == len(edges), "Duplicate project declarations in audit edges"

    root = closure["root"]
    assert root.startswith("_private." + APPLICATION_MODULE + "."), root
    assert has_scoped_name(root, APPLICATION_DECLARATION), root
    assert root in by_name, "Scoped application is missing from project edges"
    assert by_name[root]["module"] == APPLICATION_MODULE, by_name[root]
    assert closure["unresolved"] == [], closure["unresolved"]
    assert set(closure["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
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
    assert len(required) == 16 and len(set(required)) == 16
    for name in required:
        assert name in by_name, "Required supplier has no audited project declaration: " + name

    # Traverse proof values only. Type references remain in the preserved audit
    # records, but are never used to manufacture a supplier-consumption path.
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

    direct = []
    for line in (w / "logs/audit-holomorphic-oldspace.log").read_text().splitlines():
        if line.startswith("{"):
            item = json.loads(line)
            if "root" in item and "direct_value" in item:
                assert "direct_type" in item, item
                direct.append(item)
    expected_direct = set(production_roots + [root])
    assert len(direct) == 10, ("Expected nine supplier roots plus one private root", len(direct))
    assert {item["root"] for item in direct} == expected_direct
    for item in direct:
        edge = by_name[item["root"]]
        assert item["direct_type"] == edge["type"], item["root"]
        assert item["direct_value"] == edge["value"], item["root"]

    metadata = json.loads((w / "reuse-source-metadata.json").read_text())
    assert isinstance(metadata, list)
    modules = [entry["module"] for entry in metadata]
    assert len(modules) == len(set(modules)), "Duplicate source-binding modules"
    objects = []
    restored = []
    for entry in metadata:
        for key in ("module", "git_blob", "source_sha256", "repo_path", "role"):
            assert isinstance(entry.get(key), str) and entry[key], (key, entry)
        assert re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"]), entry
        assert re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"]), entry
        rebuilt = entry["role"] == RESTORATION_ROLE
        if rebuilt:
            restored.append(entry["module"])
        path = w / "lib" / (entry["module"].replace(".", "/") + ".olean")
        assert path.is_file(), str(path)
        objects.append({
            "module": entry["module"],
            "role": entry["role"],
            "git_blob": entry["git_blob"],
            "source_sha256": entry["source_sha256"],
            "repo_path": entry["repo_path"],
            "path": str(path),
            "resolved": str(path.resolve()),
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "rebuilt": rebuilt,
        })
    assert len(restored) == 7, ("Expected seven unchanged source restorations", restored)
    phase_entries = [entry for entry in objects if entry["module"] == PHASE_MODULE]
    assert len(phase_entries) == 1, phase_entries
    assert phase_entries[0]["rebuilt"] is False, "Direct phase supplier must remain cache-only"

    report = {
        "root": root,
        "scoped_application_module": APPLICATION_MODULE,
        "scoped_application_declaration": APPLICATION_DECLARATION,
        "all_required_roots_consumed": True,
        "path_edge_kind": "value_only",
        "required_production_helper_roots": production_roots,
        "accepted_suppliers_consumed_by_value": ACCEPTED_SUPPLIERS,
        "actual_value_paths": paths,
        "direct_roots": direct,
        "transitive_type_and_value_closure": closure,
        "new_production_modules": 1,
        "new_private_acceptance_modules": 1,
        "unchanged_source_restoration_modules": restored,
        "unchanged_source_restoration_count": 7,
        "new_verified_manuscript_ancestors_added": 1,
        "closed_manuscript_component": "S03 actual holomorphic finite oldspace norm comparison",
        "original_eight_field_contract_unchanged": True,
        "remaining_global_M_H_binding": (
            "Original complete Maass and holomorphic families, their actual oldspace "
            "decompositions and uniform packet suppliers remain to be bound."
        ),
        "complete_S03_regularPacket_closed": False,
        "new_external_hypotheses": [],
        "full_F041_F043_hUpper_S1_closures_added": 0,
        "numerical_coverage_added": 0,
    }
    bindings = {
        "base_commit": BASE_COMMIT,
        "direct_project_import_sources": metadata,
        "parent_commit": PARENT_COMMIT,
        "parent_cache": PARENT_CACHE,
        "parent_archive": PARENT_ARCHIVE,
        "parent_archive_sha256": PARENT_ARCHIVE_SHA256,
        "unchanged_imports_rebuilt": True,
        "unchanged_source_restoration_modules": restored,
        "unchanged_source_restoration_count": 7,
        "direct_phase_supplier_cache_only": True,
        "source_binding_scope": (
            "Pinned source metadata and actual current-lib object hashes. Exactly seven "
            "modules are unchanged-source restorations; only that metadata role marks "
            "an object rebuilt. The direct phase supplier reuses its accepted cache."
        ),
        "actual_import_objects": objects,
    }
    # All path and reuse assertions precede either success artifact.
    (w / "ROOT_CONSUMPTION.json").write_text(json.dumps(report, indent=2) + "\n")
    (w / "REUSE_SOURCE_BINDINGS.json").write_text(json.dumps(bindings, indent=2) + "\n")
    print(json.dumps({
        "root": root,
        "all_required_roots_consumed": True,
        "value_paths": len(paths),
        "production_helper_value_paths": len(production_roots),
        "accepted_supplier_value_paths": len(ACCEPTED_SUPPLIERS),
        "direct_root_records": len(direct),
        "reuse_bindings": len(metadata),
        "unchanged_source_restoration_count": len(restored),
    }))


if __name__ == "__main__":
    main()
