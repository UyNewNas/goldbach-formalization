"""Verify this original S05 application against actual proof-value edges.

Consumes successful strict/kernel/audit records; it does not invoke Lean,
rebuild imports, or infer proof consumption from a type-only occurrence.
"""
from collections import deque
import hashlib
import json
from pathlib import Path
import re
import sys


NAMESPACE = "ImbalancedChen.Part3.M001.F041Drappeau20261203"
MEASURABILITY_NAMESPACE = "ImbalancedChen.Part3.ActualContinuousCoefficientMeasurable20261209"
PACKET_NAMESPACE = "ImbalancedChen.Part3.ActualHolomorphicPacket20261209"
MEASURABILITY_MODULE = "ImbalancedChen.Part3ActualContinuousCoefficientMeasurable"
SIEVE_MODULE = "ImbalancedChen.Part3ActualRegularSieveApplication"
APPLICATION_MODULE = "SieveApplicationCheck"
APPLICATION_DECLARATION = NAMESPACE + ".checked_f041_from_original_sieve_components"
NEW_MODULES = [MEASURABILITY_MODULE, SIEVE_MODULE, APPLICATION_MODULE]
PACKET_MODULE = "ImbalancedChen.Part3ActualRegularPacketAssembly"
MEASURE_MODULE = "ImbalancedChen.Part3ActualHolomorphicPacketMeasure"
ASSEMBLY_MODULE = "ImbalancedChen.Part3ActualHolomorphicPacketAssembly"
OLDSPACE_MODULE = "ImbalancedChen.Part3ActualHolomorphicOldspacePacket"
CONTINUOUS_MODULE = "ImbalancedChen.P3BM001ActualContinuousPacket"
RESIDUE_MODULE = "ImbalancedChen.P3BM001ResidueSubpower"
TRACE_MODULE = "ImbalancedChen.P3BM001ActualSquareE2W4TraceConvergence"
SIGNED_TRACE_MODULE = "ImbalancedChen.P3BM001ActualSquareE2W4DrappeauSignedTrace"
CLASSICAL_MODULE = "ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn"
NATIVE_GEOMETRIC_MODULE = "ImbalancedChen.Part3ActualNativeRGeometric"
PREFACTOR_MODULE = "ImbalancedChen.Part3ActualContinuousCriticalPrefactor"
CACHED_ROLE = "cached_accepted"
BASE_COMMIT = "80cf34446ed27ec335fb2ff7cf6e9a2370b5ea3e"
PARENT_COMMIT = "7ef42e11f8095830c225e2c8d6f2f2815baeb7fd"
BUILD_WORKSPACE = "/workspace/b-f041-sieve-application-20261209-r1"
PARENT_CACHE = "/workspace/b-f041-regular-packet-20261209-r1"
PARENT_ARCHIVE = "f041-regular-packet-20261209.zip"
PARENT_ARCHIVE_SHA256 = "e5d05f809102be30f4aa8d27ee168098bb09d6bf422488dce30cbaa926964160"
PARENT_LEAN_PATH_SHA256 = "e923e6ebf96526e5d9f8157c7e48e83a10d2e1a6cc201a39ba6024dc97efd80b"
CLASSICAL_CONTRACT_BLOB = "3176576378d6e4c145794a96984889b78229c589"

NEW_ROOT_SPECS = [
    (MEASURABILITY_MODULE, MEASURABILITY_NAMESPACE + ".printedR_measurable"),
    (SIEVE_MODULE, NAMESPACE + ".s05_original_scalar_budget"),
    (SIEVE_MODULE, NAMESPACE + ".native_signed_energy_eq_printed"),
    (SIEVE_MODULE, NAMESPACE + ".original_cut_energy_decomposition"),
    (SIEVE_MODULE, NAMESPACE + ".regularSieve_of_classical_components"),
]
# Order and exact scoped names match AuditSieveApplication.lean. Numeric
# private discriminators come only from its compiled project edge records.
ACCEPTED_SPECS = [
    (NATIVE_GEOMETRIC_MODULE, "ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.nativeR_eq_geometric"),
    (PREFACTOR_MODULE, "ImbalancedChen.Part3.ActualContinuousCriticalPrefactor20261202.critical_prefactor_norm_sq"),
    (PACKET_MODULE, NAMESPACE + ".regularPacket_of_maass"),
    (MEASURE_MODULE, NAMESPACE + ".holomorphic_packet_integral_le"),
    (ASSEMBLY_MODULE, PACKET_NAMESPACE + ".holomorphic_formsBasis_packet_le"),
    (OLDSPACE_MODULE, PACKET_NAMESPACE + ".holomorphic_oldspace_packet_le"),
    (RESIDUE_MODULE, "ImbalancedChen.Part3.M001.divisor_pow_subpower"),
    (CONTINUOUS_MODULE, NAMESPACE + ".regularPacket_of_discrete"),
    (CONTINUOUS_MODULE, NAMESPACE + ".regularPacket_memLp_of_sieve"),
    (CONTINUOUS_MODULE, NAMESPACE + ".continuous_packet_pointwise"),
    (TRACE_MODULE, NAMESPACE + ".sourceTrace_of_classical_bounds"),
    (CLASSICAL_MODULE, NAMESPACE + ".f041RestrictedMedium_of_classical_spectral_inputs"),
]
ALIAS_SPECS = [
    (MEASURE_MODULE, NAMESPACE + ".HolomorphicIndex"),
    (MEASURE_MODULE, NAMESPACE + ".holomorphicMeasure"),
    (CONTINUOUS_MODULE, NAMESPACE + ".regularDiscreteMeasure"),
    (SIGNED_TRACE_MODULE, NAMESPACE + ".regularMeasure"),
    (SIGNED_TRACE_MODULE, NAMESPACE + ".sourceTrace"),
    (CLASSICAL_MODULE, NAMESPACE + ".signedRow"),
    (CLASSICAL_MODULE, NAMESPACE + ".regularHeight"),
    (CLASSICAL_MODULE, NAMESPACE + ".dephase"),
    (SIEVE_MODULE, NAMESPACE + ".classicalSieveInterval"),
    (SIEVE_MODULE, NAMESPACE + ".classicalMaassEnergy"),
    (SIEVE_MODULE, NAMESPACE + ".classicalHolomorphicEnergy"),
    (SIEVE_MODULE, NAMESPACE + ".classicalContinuousEnergy"),
    (SIEVE_MODULE, NAMESPACE + ".classicalSieveConstant"),
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def has_scoped_name(actual, scoped):
    return actual == scoped or actual.endswith("." + scoped)


def resolve_unique(by_name, module, scoped):
    matches = [name for name, entry in by_name.items()
               if entry["module"] == module and has_scoped_name(name, scoped)]
    assert len(matches) == 1, ("Expected one exact scoped declaration", module, scoped, matches)
    return matches[0]


def value_bfs(start, by_name):
    seen, parent, queue = {start}, {}, deque([start])
    while queue:
        name = queue.popleft()
        for dependency in by_name.get(name, {}).get("value", []):
            if dependency not in seen:
                seen.add(dependency)
                parent[dependency] = name
                queue.append(dependency)
    return seen, parent


def actual_path(start, target, parent, by_name):
    path = [target]
    while path[-1] != start:
        path.append(parent[path[-1]])
    path.reverse()
    for source, dependency in zip(path, path[1:]):
        assert dependency in by_name[source]["value"], (source, dependency)
    return path


def verified_execution_records(w):
    """Do not let a direct invocation bypass strict/kernel/audit execution."""
    strict = json.loads((w / "compile-records.json").read_text())
    kernels = json.loads((w / "kernel-records.json").read_text())
    assert [item["module"] for item in strict] == NEW_MODULES
    assert [item["module"] for item in kernels] == NEW_MODULES
    lean_path_hash = sha(w / "lean-path.txt")
    assert (w / "lean-path.txt").read_text().strip().split(":")[0] == str(w / "lib")
    for compiled, replay in zip(strict, kernels):
        module = compiled["module"]
        rel = module.replace(".", "/")
        source, obj, ilean = (
            w / "src" / (rel + ".lean"),
            w / "lib" / (rel + ".olean"),
            w / "lib" / (rel + ".ilean"),
        )
        for path in (source, obj, ilean):
            assert path.is_file() and not path.is_symlink(), str(path)
        assert compiled["exit_code"] == replay["exit_code"] == 0
        command = compiled["command"]
        assert command[0] == "/opt/lean/bin/lean"
        assert "-DElab.async=false" in command and "-DwarningAsError=true" in command
        assert Path(compiled["cwd"]).resolve() == w / "src"
        assert Path(command[command.index("-o") + 1]) == obj
        assert Path(command[command.index("-i") + 1]) == ilean
        assert (w / "src" / command[-1]).resolve() == source
        assert replay["command"][-2:] == ["/opt/lean/bin/leanchecker", module]
        assert Path(replay["cwd"]).resolve() == w / "src"
        assert replay["execution_policy"] == "serial_kernel_replay_no_dependency_rebuild"
        assert replay["lean_path_sha256"] == lean_path_hash
        for path, key in ((source, "source_sha256"), (obj, "object_sha256"), (ilean, "ilean_sha256")):
            assert compiled[key] == replay[key] == sha(path), (module, key)
        assert Path(compiled["log"]).is_file() and Path(replay["log"]).is_file()
    audit = json.loads((w / "audit-record.json").read_text())
    assert audit["exit_code"] == 0
    assert audit["audit_source_sha256"] == sha(w / "src/AuditSieveApplication.lean")
    assert audit["lean_path_sha256"] == lean_path_hash
    assert audit["closure_sha256"] == sha(w / "src/sieve-application-closure.json")
    assert audit["project_edges_sha256"] == sha(w / "src/sieve-application-project-edges.json")
    assert Path(audit["cwd"]).resolve() == w / "src"
    assert audit["command"][-1] == "AuditSieveApplication.lean"
    assert "-DElab.async=false" in audit["command"]
    assert "-DwarningAsError=true" in audit["command"]
    assert Path(audit["log"]) == w / "logs/audit-sieve-application.log"
    assert Path(audit["log"]).is_file()
    return {"compile_records": strict, "kernel_records": kernels, "audit_record": audit}


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: build_consumption.py ACCEPTED_WORKSPACE")
    w = Path(sys.argv[1]).resolve()
    execution = verified_execution_records(w)
    closure = json.loads((w / "src/sieve-application-closure.json").read_text())
    edges = json.loads((w / "src/sieve-application-project-edges.json").read_text())
    by_name = {entry["declaration"]: entry for entry in edges}
    assert len(by_name) == len(edges), "Duplicate project declarations in audit edges"
    root = closure["root"]
    assert root.startswith("_private." + APPLICATION_MODULE + "."), root
    assert has_scoped_name(root, APPLICATION_DECLARATION), root
    assert root in by_name and by_name[root]["module"] == APPLICATION_MODULE
    assert closure["unresolved"] == []
    assert set(closure["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert closure["direct_root_count"] == 6
    assert closure["consumption_edge_kind"] == "project_value_only"

    production_roots = [resolve_unique(by_name, m, n) for m, n in NEW_ROOT_SPECS]
    accepted = [resolve_unique(by_name, m, n) for m, n in ACCEPTED_SPECS]
    assert closure["new_definitions_consumed"] == []
    assert closure["accepted_suppliers_consumed"] == accepted
    required = production_roots + accepted
    assert len(required) == 17 and len(set(required)) == 17
    seen, parent = value_bfs(root, by_name)
    paths = {}
    for name in required:
        assert name in seen, "Missing actual value path (type-only is insufficient): " + name
        paths[name] = actual_path(root, name, parent, by_name)
    assert closure["project_value_reachable_constants"] == len(seen)

    direct, aliases_in_log = [], []
    for line in (w / "logs/audit-sieve-application.log").read_text().splitlines():
        if line.startswith("{"):
            item = json.loads(line)
            if "root" in item and "direct_value" in item:
                assert "direct_type" in item
                direct.append(item)
        elif line.startswith("ALIAS "):
            aliases_in_log.append(json.loads(line[len("ALIAS "):]))
    assert len(direct) == 6
    assert {item["root"] for item in direct} == set(production_roots + [root])
    for item in direct:
        assert item["direct_type"] == by_name[item["root"]]["type"]
        assert item["direct_value"] == by_name[item["root"]]["value"]

    aliases = closure["definitional_alias_observations"]
    assert aliases == aliases_in_log
    assert len(aliases) == len(ALIAS_SPECS) == 13
    alias_observations, alias_value_paths = [], {}
    for module, scoped in ALIAS_SPECS:
        matches = [item for item in aliases
                   if item["module"] == module and has_scoped_name(item["declaration"], scoped)]
        assert len(matches) == 1, (module, scoped, matches)
        item = matches[0]
        name = item["declaration"]
        present, reachable = name in by_name, name in seen
        assert item["in_type_and_value_closure"] == present
        assert item["project_value_reachable"] == reachable
        if present:
            assert item["direct_type"] == by_name[name]["type"]
            assert item["direct_value"] == by_name[name]["value"]
        if reachable:
            alias_value_paths[name] = actual_path(root, name, parent, by_name)
            status = "actual_project_value_path"
        elif present:
            status = "combined_closure_only_no_value_path"
        else:
            status = "absent_from_root_closure_no_value_path"
        alias_observations.append({
            **item, "scoped_name": scoped, "status": status,
            "required_non_inlined_value_path": False,
            "definitional_unfolding_inferred_from_absence": False,
        })

    def scoped(module, name):
        return resolve_unique(by_name, module, name)

    public = scoped(SIEVE_MODULE, NAMESPACE + ".regularSieve_of_classical_components")
    measurable = scoped(MEASURABILITY_MODULE, MEASURABILITY_NAMESPACE + ".printedR_measurable")
    native = scoped(SIEVE_MODULE, NAMESPACE + ".native_signed_energy_eq_printed")
    packet = scoped(PACKET_MODULE, NAMESPACE + ".regularPacket_of_maass")
    chains = {
        "original_continuous_coefficient_measurability": [root, public, measurable,
            scoped(NATIVE_GEOMETRIC_MODULE, ACCEPTED_SPECS[0][1])],
        "uniform_original_s05_scale_budget": [root, public,
            scoped(SIEVE_MODULE, NAMESPACE + ".s05_original_scalar_budget")],
        "native_printed_signed_normalization": [root, public, native,
            scoped(PREFACTOR_MODULE, ACCEPTED_SPECS[1][1])],
        "original_three_component_measure": [root, public,
            scoped(SIEVE_MODULE, NAMESPACE + ".original_cut_energy_decomposition")],
        "retained_regular_packet_assembly": [root, packet],
        "canonical_H_packet": [root, packet,
            scoped(MEASURE_MODULE, NAMESPACE + ".holomorphic_packet_integral_le"),
            scoped(ASSEMBLY_MODULE, PACKET_NAMESPACE + ".holomorphic_formsBasis_packet_le"),
            scoped(OLDSPACE_MODULE, PACKET_NAMESPACE + ".holomorphic_oldspace_packet_le")],
        "retained_uniform_divisor_absorption": [root, packet,
            scoped(RESIDUE_MODULE, "ImbalancedChen.Part3.M001.divisor_pow_subpower")],
        "retained_continuous_packet": [root, packet,
            scoped(CONTINUOUS_MODULE, NAMESPACE + ".regularPacket_of_discrete"),
            scoped(CONTINUOUS_MODULE, NAMESPACE + ".continuous_packet_pointwise")],
        "retained_packet_local_integrability": [root, packet,
            scoped(CONTINUOUS_MODULE, NAMESPACE + ".regularPacket_memLp_of_sieve")],
        "original_trace_convergence": [root,
            scoped(TRACE_MODULE, NAMESPACE + ".sourceTrace_of_classical_bounds")],
        "original_F041_consumer": [root,
            scoped(CLASSICAL_MODULE, NAMESPACE + ".f041RestrictedMedium_of_classical_spectral_inputs")],
    }
    ordered_paths = {}
    for label, stages in chains.items():
        full_path = [stages[0]]
        for start, target in zip(stages, stages[1:]):
            segment_seen, segment_parent = value_bfs(start, by_name)
            assert target in segment_seen, ("Missing ordered value segment", label, start, target)
            full_path.extend(actual_path(start, target, segment_parent, by_name)[1:])
        ordered_paths[label] = {"required_stages": stages, "actual_value_path": full_path}

    direct_imports = set()
    for module in NEW_MODULES:
        source = w / "src" / (module.replace(".", "/") + ".lean")
        for line in source.read_text().splitlines():
            if line.startswith("import "):
                direct_imports.update(x for x in line.split()[1:] if x.startswith("ImbalancedChen."))
    direct_imports.difference_update(NEW_MODULES)
    metadata = json.loads((w / "reuse-source-metadata.json").read_text())
    assert isinstance(metadata, list)
    modules = [item["module"] for item in metadata]
    assert len(modules) == len(set(modules)), "Duplicate source-binding modules"
    assert not set(NEW_MODULES).intersection(modules)
    required_cache_modules = direct_imports | {
        module for module, _ in ACCEPTED_SPECS + ALIAS_SPECS if module not in NEW_MODULES
    }
    assert required_cache_modules <= set(modules), (
        "Missing source/object binding for consumed accepted modules",
        sorted(required_cache_modules - set(modules)),
    )
    original_contract = next(item for item in metadata if item["module"] == CLASSICAL_MODULE)
    assert original_contract["git_blob"] == CLASSICAL_CONTRACT_BLOB
    assert sha(Path(PARENT_CACHE) / "lean-path.txt") == PARENT_LEAN_PATH_SHA256
    objects = []
    for item in metadata:
        for key in ("module", "git_blob", "source_sha256", "repo_path", "role", "expected_object_sha256"):
            assert isinstance(item.get(key), str) and item[key], (key, item)
        assert re.fullmatch(r"[0-9a-f]{40}", item["git_blob"])
        assert re.fullmatch(r"[0-9a-f]{64}", item["source_sha256"])
        assert re.fullmatch(r"[0-9a-f]{64}", item["expected_object_sha256"])
        assert item["role"] == CACHED_ROLE and item.get("rebuilt") is False, item
        relationship = "direct" if item["module"] in direct_imports else "transitive"
        if "import_relationship" in item:
            assert item["import_relationship"] == relationship, item
        path = w / "lib" / (item["module"].replace(".", "/") + ".olean")
        assert path.is_file(), str(path)
        actual_hash = sha(path)
        assert actual_hash == item["expected_object_sha256"], (item, actual_hash)
        objects.append({
            "module": item["module"], "role": item["role"],
            "git_blob": item["git_blob"], "source_sha256": item["source_sha256"],
            "repo_path": item["repo_path"], "import_relationship": relationship,
            "path": str(path), "resolved": str(path.resolve()),
            "expected_object_sha256": item["expected_object_sha256"],
            "sha256": actual_hash, "object_hash_matches_expected": True, "rebuilt": False,
        })

    module_declarations = {}
    for name, item in by_name.items():
        module_declarations.setdefault(item["module"], []).append(name)
    module_declarations = {m: sorted(names) for m, names in sorted(module_declarations.items())}
    assert set(module_declarations) == set(closure["project_modules"])
    assert sum(len(names) for names in module_declarations.values()) == closure["project_declarations"]
    report = {
        "root": root,
        "scoped_application_module": APPLICATION_MODULE,
        "scoped_application_declaration": APPLICATION_DECLARATION,
        "all_required_roots_consumed": True,
        "path_edge_kind": "value_only",
        "required_production_helper_roots": production_roots,
        "new_definitions_consumed_by_value": [],
        "required_ordered_value_paths": ordered_paths,
        "accepted_suppliers_consumed_by_value": accepted,
        "actual_value_paths": paths,
        "optional_alias_value_paths": alias_value_paths,
        "definitional_alias_observations": alias_observations,
        "direct_roots": direct,
        "transitive_type_and_value_closure": closure,
        "execution_records": execution,
        "new_production_modules": 2,
        "new_private_acceptance_modules": 1,
        "unchanged_source_restoration_modules": [],
        "unchanged_source_restoration_count": 0,
        "old_dependency_rebuild_count": 0,
        "unchanged_imports_rebuilt": False,
        "closed_manuscript_component": (
            "Conditional application of the registered original three-component S05 "
            "bounds to the unchanged regularSieve field: actual continuous coefficient "
            "measurability, signed native/printed energy normalization, original cut "
            "measure identity, finite local L2 and uniform scalar budget"
        ),
        "original_eight_field_contract_unchanged": True,
        "registered_classical_inputs_remain_explicit": [
            "Original Maass, holomorphic and continuous large-sieve component bounds",
            "Original Maass packet comparison and actual H oldspace classical inputs",
            "Original test, native trace equality, gap and exceptional inputs",
        ],
        "conditional_original_S05_application_verified": True,
        "actual_spectral_family_constructed": False,
        "complete_S05_regularSieve_closed": False,
        "complete_same_family_ClassicalInputs_closed": False,
        "new_external_hypotheses": [],
        "full_F041_F043_hUpper_S1_closures_added": 0,
        "numerical_coverage_added": 0,
        "module_declaration_map": "src/sieve-application-module-declarations.json",
    }
    bindings = {
        "base_commit": BASE_COMMIT,
        "build_workspace": BUILD_WORKSPACE,
        "inspected_workspace": str(w),
        "direct_project_import_sources": [item for item in metadata if item["module"] in direct_imports],
        "reused_project_source_bindings": metadata,
        "required_consumed_cache_modules": sorted(required_cache_modules),
        "parent_commit": PARENT_COMMIT,
        "parent_cache": PARENT_CACHE,
        "parent_archive": PARENT_ARCHIVE,
        "parent_archive_sha256": PARENT_ARCHIVE_SHA256,
        "parent_lean_path_sha256": PARENT_LEAN_PATH_SHA256,
        "cached_accepted_modules": modules,
        "cached_accepted_count": len(modules),
        "all_expected_object_hashes_match": True,
        "unchanged_imports_rebuilt": False,
        "unchanged_source_restoration_modules": [],
        "unchanged_source_restoration_count": 0,
        "old_dependency_rebuild_count": 0,
        "cached_parent_dependencies_only": True,
        "source_binding_scope": (
            "Pinned source metadata and actual current-lib object hashes compared with "
            "every expected_object_sha256. All imports have role cached_accepted and "
            "rebuilt=false. The original ClassicalInputs source blob and parent LEAN_PATH "
            "are checked. No accepted import is rebuilt or included as a new module."
        ),
        "actual_import_objects": objects,
    }
    # No success artifact is emitted before the actual execution, value-only
    # paths, alias distinctions and expected-object identities all pass.
    (w / "src/sieve-application-module-declarations.json").write_text(
        json.dumps(module_declarations, indent=2) + "\n")
    (w / "ROOT_CONSUMPTION.json").write_text(json.dumps(report, indent=2) + "\n")
    (w / "REUSE_SOURCE_BINDINGS.json").write_text(json.dumps(bindings, indent=2) + "\n")
    print(json.dumps({
        "root": root,
        "all_required_roots_consumed": True,
        "value_paths": len(paths),
        "production_helper_value_paths": len(production_roots),
        "accepted_supplier_value_paths": len(accepted),
        "required_ordered_value_paths": len(ordered_paths),
        "optional_alias_value_paths": len(alias_value_paths),
        "direct_root_records": len(direct),
        "reuse_bindings": len(metadata),
        "all_expected_object_hashes_match": True,
        "unchanged_source_restoration_count": 0,
        "old_dependency_rebuild_count": 0,
        "complete_S05_regularSieve_closed": False,
        "full_F041_F043_hUpper_S1_closures_added": 0,
    }))


if __name__ == "__main__":
    main()
