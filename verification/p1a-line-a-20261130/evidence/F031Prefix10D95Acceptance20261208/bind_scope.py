"""Bind the immutable source audit to existing successful compiler reports.

Run in the already validated round directory. This performs no compilation,
graph expansion, publication, archive creation or restoration.
"""
from pathlib import Path
import hashlib
import json


p = Path(__file__).resolve().parent
AUDIT_SHA = 'f309aea389a75f4acad667861cffd0d2da5976bbea0dcb595e5a6e81279ad3ca'
BASELINE = '3bd6f10320a7926f1a94d42c4b221b8fc9a8893f'
NUM = 'ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95'
GEO = 'ImbalancedChen.P4AOriginalCompactPrefix10Split'
MODULES = [NUM, GEO, 'Prefix10Acceptance']
ROOTS = [NUM + '.actual_d95_le', NUM + '.originalRow6_numeric',
         GEO + '.row6Integral_eq_fixed_dfs_slice',
         GEO + '.prefix10Integral_eq_fixed_dfs_take10',
         GEO + '.originalCompactThird_eq_prefix10_add_fixed_dfs_drop10',
         GEO + '.originalCompactThird_le_prefix10_add_fixed_dfs_drop10']
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def identity(file):
    raw = file.read_bytes()
    return {'file': file.relative_to(p).as_posix(), 'bytes': len(raw),
            'sha256': hashlib.sha256(raw).hexdigest()}


def read(name):
    return json.loads((p / name).read_text())


audit_identity = identity(p / 'SCOPE_AUDIT.json')
assert audit_identity['sha256'] == AUDIT_SHA, 'Unexpected source-audit bytes'
audit = read('SCOPE_AUDIT.json')
assert audit['baseline_commit'] == BASELINE
assert audit['status'] == 'PASS_SOURCE_SCOPE_AND_FINITE_ARITHMETIC_PENDING_COMPILED_EVIDENCE_BINDING'
assert audit['compiled_evidence_binding']['status'] == 'PENDING_PARENT_BINDING'
assert len(audit['finite_checks']) == 31
assert all(x['verdict'] == 'PASS' for x in audit['finite_checks'])
assert len(audit['source_mathematical_reviews']) == 8
assert all(x['verdict'] == 'PASS_SOURCE_REVIEW' for x in audit['source_mathematical_reviews'])
assert audit['issues'] == []

source_names = {module.rsplit('.', 1)[-1] + '.lean' for module in MODULES[:2]}
metadata_names = {'ROW6_REUSE_SCREEN.json', 'ROW6_SOURCE_IDENTITY.json',
                  'ROW6_GEOMETRY_SOURCE_IDENTITY.json', 'PRECHECK.md'}
assert len(audit['inputs']) == 6
assert {Path(x['file']).name for x in audit['inputs']} == source_names | metadata_names
input_bindings = []
for item in audit['inputs']:
    name = Path(item['file']).name
    file = p / 'src' / 'ImbalancedChen' / name if name in source_names else p / name
    actual = identity(file)
    assert actual['bytes'] == item['bytes'] and actual['sha256'] == item['sha256'], name
    input_bindings.append({'original_audit_path': item['file'], **actual, 'match': True})

val = read('VALIDATION.json')
dag = read('DAG_SUMMARY.json')
axioms = read('AXIOMS.json')
objects = read('NEW_OBJECT_IDENTITIES.json')
imports = read('IMPORT_IDENTITY.json')
prior = read('PRIOR_IMPORT_BINDING.json')['objects']
setup = read('SETUP.json')
assert val['status'] == 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW6_D95_AND_PREFIX10_CONSUMERS'
assert val['source_parent_commit'] == setup['source_parent_commit'] == BASELINE
assert val['repository'] == 'UyNewNas/goldbach-formalization'
assert val['branch'] == 'codex/p1a-line-a-20261130'
assert val['active_phase'] == 'S1 b=3/4' and val['formula'] == 'F031'
assert val['compiler'] == setup['compiler']
assert val['dag'] == dag and val['axioms'] == axioms and val['new_objects'] == objects

phases = val['phases']
assert len(phases) == 6 and all(x['exit_code'] == 0 for x in phases)
assert {(x['module'], x['phase']) for x in phases} == {
    (module, phase) for module in MODULES for phase in ['strict', 'kernel']}
assert len(objects) == 3 and {x['module'] for x in objects} == set(MODULES)
by_module = {x['module']: x for x in objects}
source_object_bindings = []
for module in MODULES:
    rel = Path(*module.split('.'))
    source, obj = (p / 'src' / rel).with_suffix('.lean'), (p / 'lib' / rel).with_suffix('.olean')
    assert obj.is_file() and not obj.is_symlink(), module
    si, oi = identity(source), identity(obj)
    item = by_module[module]
    assert item['ordinary_file'] is True
    assert (si['bytes'], si['sha256']) == (item['source_bytes'], item['source_sha256']), module
    assert (oi['bytes'], oi['sha256']) == (item['object_bytes'], item['object_sha256']), module
    for phase in (x for x in phases if x['module'] == module):
        assert phase['source_sha256'] == si['sha256'], module
        assert phase['object_sha256'] == oi['sha256'] and phase['object_bytes'] == oi['bytes'], module
    source_object_bindings.append({'module': module, 'source': si, 'object': oi,
                                   'strict_and_kernel_match': True})

assert dag['roots'] == ROOTS
assert dag['project_node_count'] == 1357
assert dag['new_point_root'] == ROOTS[0] and dag['new_point_root_project_nodes'] == 75
assert dag['final_bound_root'] == ROOTS[-1]
assert dag['exact_prefix10_equality_independently_audited'] == ROOTS[-2]
assert dag['project_axioms'] == [] and dag['forbidden_reachable'] == []
assert len(dag['required_reachable_from_final_bound']) == 14
assert all(x is True for x in dag['required_reachable_from_final_bound'].values())
assert len(dag['required_reachable_from_new_point_root']) == 10
assert all(x is True for x in dag['required_reachable_from_new_point_root'].values())
assert dag['new_leaf_consumes_new_point_root'] is True
dag_identity = identity(p / 'declaration-dag.json.gz')
assert (dag_identity['bytes'], dag_identity['sha256']) == (dag['dag_gzip_bytes'], dag['dag_gzip_sha256'])
assert all(root in axioms and set(axioms[root]) <= STANDARD_AXIOMS for root in ROOTS)
assert all(set(values) <= STANDARD_AXIOMS for values in axioms.values())

assert imports['count'] == len(imports['project_objects']) == 80
assert imports['prior_round_pins_matched'] == len(prior) == 78
assert imports['prior_round_pin_mismatches'] == []
old_by_module = {x['module']: x for x in prior}
imp_by_module = {x['module']: x for x in imports['project_objects']}
assert len(old_by_module) == 78 and len(imp_by_module) == 80
assert set(imp_by_module) == set(old_by_module) | set(MODULES[:2])
assert set(imports['new_imported_modules']) == set(MODULES[:2])
for module, old in old_by_module.items():
    current = imp_by_module[module]
    assert current['sha256'] == old['sha256'], module
    assert current['prior_round_pin_match'] is True and current['new_this_round'] is False
for module in MODULES[:2]:
    current = imp_by_module[module]
    assert current['sha256'] == by_module[module]['object_sha256'], module
    assert current['new_this_round'] is True and current['prior_round_pin_match'] is None
assert val['imports'] == {k: v for k, v in imports.items()
                          if k not in ['project_objects', 'ordered_lean_path']}

scope = val['scope']
assert scope['same_frozen_source_row'] == 6 and scope['new_trial2_row_ids'] == [6]
assert scope['covered_trial2_row_ids'] == [0, 1, 2, 3, 4, 5, 7, 8, 9, 6]
assert scope['new_numeric_certificates'] == 1 and scope['remaining_dfs_integrals'] == 11298
assert scope['next_source_row_id'] == 10 and scope['F031'] == scope['F037'] == 'OPEN'
for key in ['new_closed_frozen_formulas', 'new_closed_s1_roots', 'new_grid_jobs',
            'old_supplier_rebuilds', 'new_geometric_coverage']:
    assert scope[key] == 0, key
for key in ['prior_covered_ids_recounted', 'four_actual_cost_imports_restored',
            'different_3d_forest_counts_combined', 'B_C_G19_modified',
            'frozen_formula_changed', 'new_external_mathematical_input', 'S2_b_0_74816865_changed']:
    assert scope[key] is False, key
assert all(x['accepted'] is False and x['object_bytes'] == 0 for x in val['rejected_attempts'])
assert len(val['rejected_attempts']) == 3

evidence_names = ['VALIDATION.json', 'DAG_SUMMARY.json', 'AXIOMS.json',
                  'NEW_OBJECT_IDENTITIES.json', 'IMPORT_IDENTITY.json',
                  'PRIOR_IMPORT_BINDING.json', 'SETUP.json', 'declaration-dag.json.gz']
report = {
    'status': 'PASS_SOURCE_AUDIT_BOUND_TO_ACTUAL_STRICT_KERNEL_DAG_AXIOM_IMPORT_EVIDENCE',
    'date_asia_shanghai': '2026-12-08', 'baseline_commit': BASELINE,
    'postprocess_task_id_reported_by_parent': 'de8e927f46874bb5bb1bf0324f61a244',
    'source_audit': {**audit_identity, 'original_bytes_preserved': True,
                     'historical_status': audit['status'],
                     'historical_pending_field_completed_by': 'SCOPE_VALIDATION_BINDING.json'},
    'source_audit_input_bindings': input_bindings,
    'source_reviews': {'finite_pass_count': 31, 'source_math_pass_count': 8, 'issues': []},
    'evidence_identities': [identity(p / name) for name in evidence_names],
    'source_object_bindings': source_object_bindings,
    'compiled_evidence': {
        'six_strict_kernel_phases_exit_zero': True,
        'numeric_task_id': val['numeric_task_id'],
        'geometry_acceptance_task_id': val['geometry_acceptance_task_id'],
        'project_DAG_nodes': 1357, 'new_point_root_project_nodes': 75,
        'required_new_point_suppliers_reachable': 10,
        'new_leaf_consumes_new_point_root': True,
        'six_roots': ROOTS, 'root_axioms': {root: axioms[root] for root in ROOTS},
        'standard_axioms_only': True, 'imported_project_objects': 80,
        'prior_import_pins_matched': 78,
        'method': 'Cross-check the already successful postprocess reports and bind their bytes. Rehash only the three new source/object pairs; no repeated DAG expansion or old-object scan.'},
    'archive_restore_publication_gate': {
        'recorded_separately_after_this_binding': 'CHECKPOINT.json',
        'publication_requires_status': 'DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS',
        'publication_requires_all_checkpoint_phases_exit_zero': True,
        'publication_requires_restored_new_objects': 3,
        'publication_requires_actual_import_hashes_matched': 80,
        'shared_prior_imports': 78, 'standalone_complete_environment': False,
        'archive_or_checkpoint_hash_bound_here': False,
        'publication_or_restoration_claimed_by_this_binding': False,
        'reason': 'The later CHECKPOINT records archive and actual restoration. Publication is conditional on its PASS status; no forward archive hash or circular binding is introduced.'},
    'terminal_delta': {'new_unique_numeric_ids': [6], 'remaining_actual_DFS_integrals': 11298,
                       'next_source_id': 10, 'F031': 'OPEN', 'F037': 'OPEN',
                       'new_original_frozen_formula_closures': 0,
                       'new_S1_terminal_formula_closures': 0,
                       'new_geometric_coverage': 0},
    'binding_script': identity(Path(__file__).resolve()),
}
assert identity(p / 'SCOPE_AUDIT.json') == audit_identity, 'Source audit changed during binding'
destination = p / 'SCOPE_VALIDATION_BINDING.json'
destination.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
assert identity(p / 'SCOPE_AUDIT.json') == audit_identity
print(json.dumps({'status': report['status'], **identity(destination)}, ensure_ascii=False))
