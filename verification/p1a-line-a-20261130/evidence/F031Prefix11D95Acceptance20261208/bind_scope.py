from pathlib import Path
import json, hashlib

p = Path(__file__).resolve().parent
baseline = '3be03bbefd6ef7078d250ad3757e411ec1f7fece'
audit_sha = 'fd710b618cf08e10a40f35a3888826da48291d58b764a66efb7d81101ba8be0d'
modules = ['ImbalancedChen.P2OriginalCompactPrimitive2DRow10D95',
           'ImbalancedChen.P4AOriginalCompactPrefix11Split', 'Prefix11Acceptance']
num, geo = modules[0] + '.', modules[1] + '.'
roots = [num + 'originalRow10_numeric', geo + 'row10Integral_eq_fixed_dfs_slice',
         geo + 'prefix11Integral_eq_fixed_dfs_take11',
         geo + 'originalCompactThird_eq_prefix11_add_fixed_dfs_drop11',
         geo + 'originalCompactThird_le_prefix11_add_fixed_dfs_drop11']

def identity(f):
    raw = f.read_bytes()
    return {'file': f.relative_to(p).as_posix(), 'bytes': len(raw),
            'sha256': hashlib.sha256(raw).hexdigest()}

def read(name):
    return json.loads((p / name).read_text())

ai = identity(p / 'SCOPE_AUDIT.json')
assert ai['sha256'] == audit_sha
audit = read('SCOPE_AUDIT.json')
assert audit['baseline_commit'] == baseline
assert audit['status'] == 'PASS_SOURCE_SCOPE_AND_FINITE_ARITHMETIC_PENDING_COMPILED_EVIDENCE_BINDING'
assert audit['compiled_evidence_binding']['status'] == 'PENDING_PARENT_BINDING'
assert len(audit['finite_checks']) == 32 and all(x['verdict'] == 'PASS' for x in audit['finite_checks'])
assert len(audit['source_mathematical_reviews']) == 8
assert all(x['verdict'] == 'PASS_SOURCE_REVIEW' for x in audit['source_mathematical_reviews'])
assert audit['issues'] == []
source_names = {m.split('.')[-1] + '.lean' for m in modules[:2]}
metadata = {'ROW10_REUSE_SCREEN.json', 'ROW10_SOURCE_IDENTITY.json',
            'ROW10_GEOMETRY_SOURCE_IDENTITY.json', 'SUPPLIER_SOURCE_READ.json', 'PRECHECK.md'}
assert len(audit['inputs']) == 7
assert {Path(x['file']).name for x in audit['inputs']} == source_names | metadata
inputs = []
for item in audit['inputs']:
    name = Path(item['file']).name
    f = p / 'src/ImbalancedChen' / name if name in source_names else p / name
    actual = identity(f)
    assert actual['sha256'] == item['sha256'] and actual['bytes'] == item['bytes'], name
    inputs.append({'original_audit_path': item['file'], **actual, 'match': True})
assert identity(p / 'COST_FRONTIER.md')['sha256'] == '10c7fc70ed2649b0ca28f184c195d2426b644ded531838cea044e13e6dcec5d0'
val, dag, axioms = read('VALIDATION.json'), read('DAG_SUMMARY.json'), read('AXIOMS.json')
objects, imports = read('NEW_OBJECT_IDENTITIES.json'), read('IMPORT_IDENTITY.json')
old = read('PRIOR_IMPORT_BINDING.json')['objects']
assert val['status'] == 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW10_D95_AND_PREFIX11_CONSUMERS'
assert val['source_parent_commit'] == read('SETUP.json')['source_parent_commit'] == baseline
assert val['repository'] == 'UyNewNas/goldbach-formalization'
assert val['branch'] == 'codex/p1a-line-a-20261130'
assert val['dag'] == dag and val['axioms'] == axioms and val['new_objects'] == objects
assert val['active_phase'] == 'S1 b=3/4' and val['formula'] == 'F031'
phases = val['phases']
assert len(phases) == 6 and all(x['exit_code'] == 0 for x in phases)
assert {(x['module'], x['phase']) for x in phases} == {
    (module, phase) for module in modules for phase in ['strict', 'kernel']}
assert len(objects) == 3 and {x['module'] for x in objects} == set(modules)
bindings = []
for obj in objects:
    rel = Path(*obj['module'].split('.'))
    source, compiled = (p / 'src' / rel).with_suffix('.lean'), (p / 'lib' / rel).with_suffix('.olean')
    assert source.is_file() and not source.is_symlink()
    assert compiled.is_file() and not compiled.is_symlink() and obj['ordinary_file'] is True
    si, oi = identity(source), identity(compiled)
    assert (si['bytes'], si['sha256']) == (obj['source_bytes'], obj['source_sha256'])
    assert (oi['bytes'], oi['sha256']) == (obj['object_bytes'], obj['object_sha256'])
    for phase in (x for x in phases if x['module'] == obj['module']):
        assert phase['source_sha256'] == si['sha256'] and phase['object_sha256'] == oi['sha256']
        if phase['phase'] == 'strict':
            assert '-DwarningAsError=true' in phase['command']
        else:
            assert '/opt/lean/bin/leanchecker' in phase['command']
    bindings.append({'module': obj['module'], 'source': si, 'object': oi, 'strict_and_kernel_match': True})
assert dag['roots'] == roots and dag['project_node_count'] == 1380
assert dag['new_numeric_root'] == roots[0] and dag['new_numeric_root_project_nodes'] == 561
assert dag['final_bound_root'] == roots[-1]
assert dag['exact_prefix11_equality_independently_audited'] == roots[-2]
assert dag['project_axioms'] == [] and dag['forbidden_reachable'] == []
assert len(dag['required_reachable_from_final_bound']) == 12
assert len(dag['required_reachable_from_new_numeric_root']) == 10
assert all(x is True for x in dag['required_reachable_from_final_bound'].values())
assert all(x is True for x in dag['required_reachable_from_new_numeric_root'].values())
for supplier in audit['compiled_evidence_binding']['required_direct_new_leaf_reuse']:
    assert dag['required_reachable_from_new_numeric_root'][supplier] is True
di = identity(p / 'declaration-dag.json.gz')
assert (di['bytes'], di['sha256']) == (dag['dag_gzip_bytes'], dag['dag_gzip_sha256'])
assert all(root in axioms for root in roots)
assert all(set(values) <= {'propext', 'Classical.choice', 'Quot.sound'} for values in axioms.values())
assert imports['count'] == len(imports['project_objects']) == 82
assert imports['prior_round_pins_matched'] == len(old) == 80
assert imports['prior_round_pin_mismatches'] == []
old_by_name = {x['module']: x for x in old}
actual_by_name = {x['module']: x for x in imports['project_objects']}
assert len(old_by_name) == 80 and len(actual_by_name) == 82
assert set(actual_by_name) == set(old_by_name) | set(modules[:2])
for name, item in old_by_name.items():
    actual = actual_by_name[name]
    assert actual['sha256'] == item['sha256'] and actual['prior_round_pin_match'] is True
assert val['imports'] == {k: v for k, v in imports.items() if k not in ['project_objects', 'ordered_lean_path']}
scope = val['scope']
assert scope['new_trial2_row_ids'] == [10] and scope['same_frozen_source_row'] == 10
assert scope['remaining_dfs_integrals'] == 11297 and scope['next_source_row_id'] == 11
assert scope['F031'] == scope['F037'] == 'OPEN'
for key in ['new_gap_point_certificates', 'new_grid_jobs', 'old_supplier_rebuilds',
            'new_geometric_coverage', 'new_closed_frozen_formulas', 'new_closed_s1_roots']:
    assert scope[key] == 0, key
for key in ['prior_covered_ids_recounted', 'frozen_formula_changed', 'B_C_G19_modified',
            'new_external_mathematical_input', 'S2_b_0_74816865_changed', 'next_id11_D95_gate_valid']:
    assert scope[key] is False, key
assert val['rejected_attempts'] == []
evidence = ['VALIDATION.json', 'DAG_SUMMARY.json', 'AXIOMS.json', 'NEW_OBJECT_IDENTITIES.json',
            'IMPORT_IDENTITY.json', 'PRIOR_IMPORT_BINDING.json', 'SETUP.json',
            'declaration-dag.json.gz', 'COST_FRONTIER.md']
report = {
    'status': 'PASS_SOURCE_AUDIT_BOUND_TO_ACTUAL_STRICT_KERNEL_DAG_AXIOM_IMPORT_EVIDENCE',
    'date_asia_shanghai': '2026-12-08', 'baseline_commit': baseline,
    'postprocess_task_id': '4e7a8bf3279f4fe5af14b78b80d4e158',
    'source_audit': {**ai, 'original_bytes_preserved': True,
                     'historical_status': audit['status'],
                     'historical_pending_field_completed_by': 'SCOPE_VALIDATION_BINDING.json'},
    'source_audit_input_bindings': inputs,
    'source_reviews': {'finite_pass_count': 32, 'source_math_pass_count': 8, 'issues': []},
    'evidence_identities': [identity(p / name) for name in evidence],
    'source_object_bindings': bindings,
    'compiled_evidence': {
        'six_strict_kernel_phases_exit_zero': True,
        'task_id': val['numeric_geometry_acceptance_task_id'],
        'project_DAG_nodes': 1380, 'new_numeric_root_project_nodes': 561,
        'required_new_numeric_suppliers_reachable': 10, 'five_roots': roots,
        'root_axioms': {root: axioms[root] for root in roots}, 'standard_axioms_only': True,
        'imported_project_objects': 82, 'prior_import_pins_matched': 80,
        'method': 'Bind the already successful source/compiled reports and three actual source/object pairs; no old-object recompile or repeated declaration expansion.'},
    'archive_restore_publication_gate': {
        'recorded_separately_after_this_binding': 'CHECKPOINT.json',
        'publication_requires_status': 'DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS',
        'publication_requires_all_checkpoint_phases_exit_zero': True,
        'publication_requires_restored_new_objects': 3,
        'publication_requires_actual_import_hashes_matched': 82,
        'shared_prior_imports': 80, 'standalone_complete_environment': False,
        'archive_or_checkpoint_hash_bound_here': False,
        'publication_or_restoration_claimed_by_this_binding': False},
    'terminal_delta': {'new_unique_numeric_ids': [10], 'remaining_actual_DFS_integrals': 11297,
                       'next_source_id': 11, 'next_D95_gate_valid': False,
                       'F031': 'OPEN', 'F037': 'OPEN', 'new_gap_point_certificates': 0,
                       'new_original_frozen_formula_closures': 0,
                       'new_S1_terminal_formula_closures': 0, 'new_geometric_coverage': 0},
    'binding_script': identity(Path(__file__).resolve()),
}
assert identity(p / 'SCOPE_AUDIT.json') == ai
dst = p / 'SCOPE_VALIDATION_BINDING.json'
dst.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'status': report['status'], **identity(dst)}))
