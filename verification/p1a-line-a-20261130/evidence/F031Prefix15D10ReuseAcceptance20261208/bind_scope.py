"""Bind the unchanged ID53 source audit to the actual compiled receipts.

Run in the completed remote workroot, before archive/restore:
  python3 bind_scope.py POSTPROCESS_TASK_ID --audit-sha SHA256 --cost-sha SHA256
All identity arguments refer to this independently reviewed source revision.
This script neither compiles Lean nor changes the source-only audit.
"""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import re

p = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("postprocess_task_id", help="Actual successful ID53 postprocess task ID; required, no historical default.")
parser.add_argument("--audit-sha", required=True, help="Independently frozen current SCOPE_AUDIT SHA256.")
parser.add_argument("--cost-sha", required=True, help="Independently frozen current COST_FRONTIER SHA256.")
args = parser.parse_args()
assert re.fullmatch(r"[0-9a-f]{32}", args.postprocess_task_id)
assert re.fullmatch(r"[0-9a-f]{64}", args.audit_sha)
assert re.fullmatch(r"[0-9a-f]{64}", args.cost_sha)
baseline = "8148526b703b8caae6280911f9c9724b153d6d3d"
modules = ["ImbalancedChen.P2OriginalCompactPrimitive2DRow53D10",
           "ImbalancedChen.P4AOriginalCompactPrefix15Split", "Prefix15Acceptance"]
num, geo = modules[0] + ".", modules[1] + "."
roots = [num + "originalRow53_numeric", geo + "row53Integral_eq_fixed_dfs_slice",
         geo + "prefix15Integral_eq_fixed_dfs_take15",
         geo + "originalCompactThird_eq_prefix15_add_fixed_dfs_drop15",
         geo + "originalCompactThird_le_prefix15_add_fixed_dfs_drop15"]


def identity(path):
    raw = path.read_bytes()
    return {"file": path.relative_to(p).as_posix(), "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest()}


def read(name):
    return json.loads((p / name).read_text())


ai = identity(p / "SCOPE_AUDIT.json")
assert ai["sha256"] == args.audit_sha, "unexpected source-audit bytes"
audit = read("SCOPE_AUDIT.json")
assert audit["baseline_commit"] == baseline
assert audit["status"] == "PASS_SOURCE_SCOPE_AND_FINITE_ARITHMETIC_PENDING_COMPILED_EVIDENCE_BINDING"
assert audit["compiled_binding"] == "PENDING_PARENT_BINDING"
assert audit["compiled_evidence_binding"]["status"] == "PENDING_PARENT_BINDING"
assert audit["finite_checks"] and all(x["verdict"] == "PASS" for x in audit["finite_checks"])
assert audit["source_mathematical_reviews"]
assert all(x["verdict"] == "PASS_SOURCE_REVIEW" for x in audit["source_mathematical_reviews"])
assert audit["issues"] == []
source_names = {m.split(".")[-1] + ".lean" for m in modules[:2]}
metadata = {"ROW53_REUSE_SCREEN.json", "ROW53_SOURCE_IDENTITY.json",
            "ROW53_GEOMETRY_PRECHECK.json", "ROW53_GEOMETRY_SOURCE_IDENTITY.json", "PRECHECK.md"}
assert len(audit["inputs"]) == 7
assert {Path(x["file"]).name for x in audit["inputs"]} == source_names | metadata
input_bindings = []
for item in audit["inputs"]:
    name = Path(item["file"]).name
    path = p / "src/ImbalancedChen" / name if name in source_names else p / name
    actual = identity(path)
    assert (actual["bytes"], actual["sha256"]) == (item["bytes"], item["sha256"]), name
    input_bindings.append({"original_audit_path": item["file"], **actual, "match": True})
assert identity(p / "COST_FRONTIER.md")["sha256"] == args.cost_sha

val, dag, axioms = read("VALIDATION.json"), read("DAG_SUMMARY.json"), read("AXIOMS.json")
objects, imports = read("NEW_OBJECT_IDENTITIES.json"), read("IMPORT_IDENTITY.json")
prior = read("PRIOR_IMPORT_BINDING.json")["objects"]
assert val["status"] == "STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW53_D10_REUSE_AND_PREFIX15_CONSUMERS"
assert val["source_parent_commit"] == read("SETUP.json")["source_parent_commit"] == baseline
assert val["repository"] == "UyNewNas/goldbach-formalization"
assert val["branch"] == "codex/p1a-line-a-20261130"
assert val["active_phase"] == "S1 b=3/4" and val["formula"] == "F031"
assert val["dag"] == dag and val["axioms"] == axioms and val["new_objects"] == objects
phases = val["phases"]
assert len(phases) == 6 and all(x["exit_code"] == 0 for x in phases)
assert {(x["module"], x["phase"]) for x in phases} == {
    (module, phase) for module in modules for phase in ["strict", "kernel"]}
assert val["total_phase_seconds"] == round(sum(x["seconds"] for x in phases), 3)
assert len(objects) == 3 and {x["module"] for x in objects} == set(modules)
source_object_bindings = []
for obj in objects:
    rel = Path(*obj["module"].split("."))
    source = (p / "src" / rel).with_suffix(".lean")
    compiled = (p / "lib" / rel).with_suffix(".olean")
    assert source.is_file() and not source.is_symlink()
    assert compiled.is_file() and not compiled.is_symlink() and obj["ordinary_file"] is True
    si, oi = identity(source), identity(compiled)
    assert (si["bytes"], si["sha256"]) == (obj["source_bytes"], obj["source_sha256"])
    assert (oi["bytes"], oi["sha256"]) == (obj["object_bytes"], obj["object_sha256"])
    for phase in (x for x in phases if x["module"] == obj["module"]):
        assert phase["source_sha256"] == si["sha256"]
        assert (phase["object_bytes"], phase["object_sha256"]) == (oi["bytes"], oi["sha256"])
        if phase["phase"] == "strict":
            assert "-DwarningAsError=true" in phase["command"]
        else:
            assert "/opt/lean/bin/leanchecker" in phase["command"]
    source_object_bindings.append({"module": obj["module"], "source": si, "object": oi,
                                   "strict_and_kernel_match": True})

assert dag["roots"] == roots
assert audit["compiled_evidence_binding"]["independent_required_roots"] == roots
assert dag["new_numeric_root"] == roots[0] and dag["final_bound_root"] == roots[-1]
assert dag["exact_prefix15_equality_independently_audited"] == roots[-2]
assert dag["project_axioms"] == [] and dag["forbidden_reachable"] == []
assert dag["old_actual_leaf_numeric_roots_in_new_numeric_closure"] == []
assert dag["new_endpoint_declarations"] == []
assert dag["new_raw_normalization_wrapper_required"] is False
for key in ["required_reachable_from_final_bound", "required_reachable_from_new_numeric_root"]:
    assert dag[key] and all(value is True for value in dag[key].values()), key
di = identity(p / "declaration-dag.json.gz")
assert (di["bytes"], di["sha256"]) == (dag["dag_gzip_bytes"], dag["dag_gzip_sha256"])
actual_dag = json.loads(gzip.decompress((p / "declaration-dag.json.gz").read_bytes()))
nodes = {item["name"]: item for item in actual_dag["nodes"]}
assert len(nodes) == len(actual_dag["nodes"]) == actual_dag["project_node_count"] == dag["project_node_count"]
assert actual_dag["roots"] == roots


def closure(root):
    seen, todo = set(), [root]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if name in nodes:
            todo.extend(nodes[name]["type_edges"] + nodes[name]["value_edges"])
    return seen


numeric_seen, final_seen = closure(roots[0]), closure(roots[-1])
assert len(set(nodes) & numeric_seen) == dag["new_numeric_root_project_nodes"]
assert len(set(nodes) & final_seen) == dag["final_root_project_nodes"]
for key, seen in [("required_reachable_from_new_numeric_root", numeric_seen),
                  ("required_reachable_from_final_bound", final_seen)]:
    assert all(name in seen for name in dag[key]), key
auditor_reuse = {name: name in numeric_seen for name in
                audit["compiled_evidence_binding"]["required_direct_new_leaf_reuse"]}
assert auditor_reuse and all(auditor_reuse.values())
auditor_adapters = {}
for suffix in audit["compiled_evidence_binding"]["required_private_new_leaf_adapters"]:
    found = [name for name in nodes if name.endswith(suffix)]
    assert len(found) == 1 and found[0] in numeric_seen, (suffix, found)
    auditor_adapters[found[0]] = True
assert all(name not in numeric_seen for name in
           audit["compiled_evidence_binding"]["forbidden_old_actual_roots_in_new_numeric_closure"])
old_actual_roots = sorted(name for name in numeric_seen
                          if re.search(r"\.original(?:Leaf0\w*|Row17|Row13)_numeric$", name))
assert old_actual_roots == [], old_actual_roots
assert all(root in nodes and root in axioms for root in roots)
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
assert all(set(values) <= allowed_axioms for values in axioms.values())

assert imports["count"] == len(imports["project_objects"]) == 90
assert imports["prior_round_pins_matched"] == len(prior) == 88
assert imports["prior_round_pin_mismatches"] == []
old_by_name = {x["module"]: x for x in prior}
actual_by_name = {x["module"]: x for x in imports["project_objects"]}
assert len(old_by_name) == 88 and len(actual_by_name) == 90
assert set(actual_by_name) == set(old_by_name) | set(modules[:2])
assert set(imports["new_imported_modules"]) == set(modules[:2])
assert imports["bytes"] == sum(x["bytes"] for x in imports["project_objects"])
for name, old in old_by_name.items():
    current = actual_by_name[name]
    assert (current["bytes"], current["sha256"]) == (old["bytes"], old["sha256"]), name
    assert current["prior_round_pin_match"] is True and current["new_this_round"] is False
for obj in objects[:]:
    if obj["module"] in modules[:2]:
        current = actual_by_name[obj["module"]]
        assert (current["bytes"], current["sha256"]) == (obj["object_bytes"], obj["object_sha256"])
        assert current["new_this_round"] is True
assert val["imports"] == {k: v for k, v in imports.items()
                          if k not in ["project_objects", "ordered_lean_path"]}
scope = val["scope"]
assert scope["same_frozen_source_row"] == 53 and scope["new_trial2_row_ids"] == [53]
assert scope["covered_trial2_row_ids"] == [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11, 17, 13, 53]
assert scope["new_numeric_certificates"] == 1
assert scope["total_grouped_and_single_certificates_consumed"] == 8
assert scope["remaining_dfs_integrals"] == 11293 and scope["next_source_row_id"] == 14
assert scope["actual_off_diagonal_coefficient"] == 4
assert scope["F031"] == scope["F037"] == "OPEN"
for key in ["new_gap_point_certificates", "new_log_value_certificates", "new_inner_ceil_certificates",
            "new_outer_ceil_certificates", "new_gap_point_tables", "new_grid_jobs", "old_supplier_rebuilds",
            "new_geometric_coverage", "new_closed_frozen_formulas", "new_closed_s1_roots"]:
    assert scope[key] == 0, key
for key in ["prior_covered_ids_recounted", "frozen_formula_changed", "B_C_G19_modified",
            "new_external_mathematical_input", "S2_b_0_74816865_changed", "next_id14_gate_reviewed",
            "old_actual_leaf_integrals_used_as_geometry_coverage", "four_actual_cost_imports_restored",
            "different_3d_forest_counts_combined"]:
    assert scope[key] is False, key

rejected = val["rejected_attempts"]
failed_identities = []
for item in rejected:
    assert item["accepted"] is False and item["accepted_coverage_delta"] == 0
    ri, si = identity(p / item["file"]), identity(p / item["source_snapshot"])
    assert ri["sha256"] == item["sha256"] and si["sha256"] == item["source_sha256"]
    assert any(x["exit_code"] != 0 for x in read(item["file"])["phases"])
    failed_identities.extend([ri, si])
assert val["compile_phase_seconds_including_rejected_attempts"] == round(
    sum(x["seconds"] for x in phases) + sum(x["seconds"] for x in rejected), 3)
transport = read("SETUP_TRANSPORT.json")
assert val["setup_transport"] == transport
assert transport["proof_scope_changed"] is False
assert isinstance(transport["initial_task_exit_code"], int)
if transport["initial_task_exit_code"] != 0:
    assert transport["repair_task_exit_code"] == 0
    assert transport["initial_Lean_executed"] is False
assert val["existing_private_name_tooling"] == read("EXISTING_PRIVATE_TOOLING.json")
assert val["github_release_uploaded"] is False
evidence = ["VALIDATION.json", "DAG_SUMMARY.json", "AXIOMS.json", "NEW_OBJECT_IDENTITIES.json",
            "IMPORT_IDENTITY.json", "PRIOR_IMPORT_BINDING.json", "SETUP.json",
            "declaration-dag.json.gz", "COST_FRONTIER.md", "SETUP_TRANSPORT.json",
            "EXISTING_PRIVATE_TOOLING.json"]
raw_receipts = sorted({phase["raw_log_file"] for phase in phases})
for name in raw_receipts:
    raw = read(name)
    assert all(x["exit_code"] == 0 for x in raw["phases"])
    assert {(x["module"], x["phase"], x["source_sha256"], x["object_sha256"])
            for x in raw["phases"]} == {
                (x["module"], x["phase"], x["source_sha256"], x["object_sha256"])
                for x in phases if x["raw_log_file"] == name}
report = {
    "status": "PASS_SOURCE_AUDIT_BOUND_TO_ACTUAL_STRICT_KERNEL_DAG_AXIOM_IMPORT_EVIDENCE",
    "date_asia_shanghai": "2026-12-08", "baseline_commit": baseline,
    "postprocess_task_id": args.postprocess_task_id,
    "source_audit": {**ai, "original_bytes_preserved": True, "historical_status": audit["status"],
                     "historical_pending_field_completed_by": "SCOPE_VALIDATION_BINDING.json"},
    "source_audit_input_bindings": input_bindings,
    "source_reviews": {"finite_pass_count": len(audit["finite_checks"]),
                       "source_math_pass_count": len(audit["source_mathematical_reviews"]), "issues": []},
    "evidence_identities": [identity(p / name) for name in evidence + raw_receipts] + failed_identities,
    "source_object_bindings": source_object_bindings,
    "compiled_evidence": {
        "six_strict_kernel_phases_exit_zero": True,
        "task_id": val["numeric_geometry_acceptance_task_id"],
        "project_DAG_nodes": dag["project_node_count"],
        "new_numeric_root_project_nodes": dag["new_numeric_root_project_nodes"],
        "final_root_project_nodes": dag["final_root_project_nodes"],
        "required_new_numeric_suppliers_reachable": len(dag["required_reachable_from_new_numeric_root"]),
        "five_roots": roots, "root_axioms": {root: axioms[root] for root in roots},
        "standard_axioms_only": True, "project_axioms": [], "forbidden_reachable": [],
        "independent_auditor_direct_leaf_suppliers": auditor_reuse,
        "independent_auditor_private_leaf_adapters": auditor_adapters,
        "old_actual_leaf_numeric_roots_in_new_numeric_closure": old_actual_roots,
        "new_endpoint_declarations": [],
        "imported_project_objects": imports["count"],
        "prior_import_pins_matched": imports["prior_round_pins_matched"],
        "method": "Bind successful reports and exact source/object pairs; derive closure counts from the actual DAG. No Lean compile, old-object rebuild or new supplier probe."},
    "archive_restore_publication_gate": {
        "recorded_separately_after_this_binding": "CHECKPOINT.json",
        "publication_requires_status": "DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS",
        "publication_requires_all_checkpoint_phases_exit_zero": True,
        "publication_requires_restored_new_objects": len(objects),
        "publication_requires_actual_import_hashes_matched": imports["count"],
        "shared_prior_imports": len(prior), "standalone_complete_environment": False,
        "archive_or_checkpoint_hash_bound_here": False,
        "publication_or_restoration_claimed_by_this_binding": False},
    "terminal_delta": {
        "new_unique_numeric_ids": [53], "remaining_actual_DFS_integrals": 11293,
        "next_source_id_handoff_only": 14, "next_source_gate_reviewed": False,
        "F031": "OPEN", "F037": "OPEN",
        "new_gap_point_certificates": 0, "new_log_value_certificates": 0,
        "new_inner_ceil_certificates": 0, "new_outer_ceil_certificates": 0,
        "new_point_tables": 0, "new_geometric_coverage": 0,
        "new_original_frozen_formula_closures": 0, "new_S1_terminal_formula_closures": 0},
    "failed_attempts_preserved": rejected,
    "setup_transport_preserved": transport,
    "binding_script": identity(Path(__file__).resolve()),
}
assert identity(p / "SCOPE_AUDIT.json") == ai, "source audit was modified"
destination = p / "SCOPE_VALIDATION_BINDING.json"
destination.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"status": report["status"], **identity(destination)}))
