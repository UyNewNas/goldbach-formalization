from pathlib import Path
import json, hashlib, gzip

p = Path(__file__).resolve().parent
baseline = '3addfa521b5bcd1ea6a1c0df74f93a87f0a86da3'
audit_sha = '2fc6d2d314c64c38e4d20733221d1a52b4649d547008e520e2554ff6e62107ba'
modules = ['ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9',
           'ImbalancedChen.P4AOriginalCompactPrefix12Split', 'Prefix12Acceptance']
num, geo = modules[0] + '.', modules[1] + '.'
roots = [num + 'originalRow11_numeric', geo + 'row11_raw_bounds_region',
         geo + 'row11Integral_eq_fixed_dfs_slice',
         geo + 'prefix12Integral_eq_fixed_dfs_take12',
         geo + 'originalCompactThird_eq_prefix12_add_fixed_dfs_drop12',
         geo + 'originalCompactThird_le_prefix12_add_fixed_dfs_drop12']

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
assert len(audit['source_mathematical_reviews']) == 9
assert all(x['verdict'] == 'PASS_SOURCE_REVIEW' for x in audit['source_mathematical_reviews'])
assert audit['issues'] == []
source_names = {m.split('.')[-1] + '.lean' for m in modules[:2]}
metadata = {'ROW11_REUSE_SCREEN.json', 'ROW11_SOURCE_IDENTITY.json',
            'ROW11_GEOMETRY_SOURCE_IDENTITY.json', 'SUPPLIER_CURRENT_BINDING.json',
            'SUPPLIER_INTERFACE_PROBE.json', 'PRECHECK.md'}
assert len(audit['inputs']) == 8
assert {Path(x['file']).name for x in audit['inputs']} == source_names | metadata
inputs = []
for item in audit['inputs']:
    name = Path(item['file']).name
    f = p / 'src/ImbalancedChen' / name if name in source_names else p / name
    actual = identity(f)
    assert actual['sha256'] == item['sha256'] and actual['bytes'] == item['bytes'], name
    inputs.append({'original_audit_path': item['file'], **actual, 'match': True})
assert identity(p / 'COST_FRONTIER.md')['sha256'] == 'ddd2cb21718e3c1e3ee3d6f5269cab55149d89a5ddeeb1b7686e85c681412d78'
val, dag, axioms = read('VALIDATION.json'), read('DAG_SUMMARY.json'), read('AXIOMS.json')
objects, imports = read('NEW_OBJECT_IDENTITIES.json'), read('IMPORT_IDENTITY.json')
old = read('PRIOR_IMPORT_BINDING.json')['objects']
assert val['status'] == 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW11_D7D9_AND_PREFIX12_CONSUMERS'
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
assert dag['roots'] == roots and dag['project_node_count'] == 1423
assert dag['new_numeric_root'] == roots[0] and dag['new_numeric_root_project_nodes'] == 602
assert dag['final_bound_root'] == roots[-1]
assert dag['exact_prefix12_equality_independently_audited'] == roots[-2]
assert dag['project_axioms'] == [] and dag['forbidden_reachable'] == []
assert len(dag['required_reachable_from_final_bound']) == 12
assert len(dag['required_reachable_from_new_numeric_root']) == 24
assert all(x is True for x in dag['required_reachable_from_final_bound'].values())
assert all(x is True for x in dag['required_reachable_from_new_numeric_root'].values())
di = identity(p / 'declaration-dag.json.gz')
assert (di['bytes'], di['sha256']) == (dag['dag_gzip_bytes'], dag['dag_gzip_sha256'])
actual_dag = json.loads(gzip.decompress((p / 'declaration-dag.json.gz').read_bytes()))
nodes = {item['name']: item for item in actual_dag['nodes']}
assert actual_dag['roots'] == roots and len(nodes) == 1423
seen, todo = set(), [roots[0]]
while todo:
    name = todo.pop()
    if name in seen:
        continue
    seen.add(name)
    if name in nodes:
        todo.extend(nodes[name]['type_edges'] + nodes[name]['value_edges'])
assert len(set(nodes) & seen) == 602
auditor_reuse = {name: name in seen for name in
                audit['compiled_evidence_binding']['required_direct_new_leaf_reuse']}
assert len(auditor_reuse) == 10 and all(auditor_reuse.values())
assert dag['raw_row11_normalization_independently_audited'] == roots[1]
assert len(dag['raw_region_required_reachable']) == 2
assert all(dag['raw_region_required_reachable'].values())
point_roots = [num + 'actual_d7_le', num + 'actual_d9_le']
assert set(dag['point_endpoint_dependencies']) == set(point_roots)
for endpoint in point_roots:
    checks = dag['point_endpoint_dependencies'][endpoint]['required_reachable']
    assert len(checks) == 8 and all(checks.values())
assert set(audit['compiled_evidence_binding']['independent_required_roots']) <= set(roots + point_roots)
assert all(root in nodes and root in axioms for root in roots + point_roots)
assert all(root in axioms for root in roots)
assert all(set(values) <= {'propext', 'Classical.choice', 'Quot.sound'} for values in axioms.values())
assert imports['count'] == len(imports['project_objects']) == 84
assert imports['prior_round_pins_matched'] == len(old) == 82
assert imports['prior_round_pin_mismatches'] == []
old_by_name = {x['module']: x for x in old}
actual_by_name = {x['module']: x for x in imports['project_objects']}
assert len(old_by_name) == 82 and len(actual_by_name) == 84
assert set(actual_by_name) == set(old_by_name) | set(modules[:2])
for name, item in old_by_name.items():
    actual = actual_by_name[name]
    assert actual['sha256'] == item['sha256'] and actual['prior_round_pin_match'] is True
assert val['imports'] == {k: v for k, v in imports.items() if k not in ['project_objects', 'ordered_lean_path']}
scope = val['scope']
assert scope['new_trial2_row_ids'] == [11] and scope['same_frozen_source_row'] == 11
assert scope['remaining_dfs_integrals'] == 11296 and scope['next_source_row_id'] == 17
assert scope['F031'] == scope['F037'] == 'OPEN'
assert scope['new_gap_point_certificates'] == 2
for key in ['new_gap_point_tables', 'new_grid_jobs', 'old_supplier_rebuilds',
            'new_geometric_coverage', 'new_closed_frozen_formulas', 'new_closed_s1_roots']:
    assert scope[key] == 0, key
for key in ['prior_covered_ids_recounted', 'frozen_formula_changed', 'B_C_G19_modified',
            'new_external_mathematical_input', 'S2_b_0_74816865_changed', 'next_id17_gate_reviewed']:
    assert scope[key] is False, key
assert len(val['rejected_attempts']) == 1
rejected = val['rejected_attempts'][0]
assert rejected['accepted'] is False and rejected['exit_code'] == 1 and rejected['object_bytes'] == 0
assert identity(p / rejected['file'])['sha256'] == rejected['sha256']
assert identity(p / rejected['source_snapshot'])['sha256'] == rejected['source_sha256']
assert val['setup_transport'] == read('SETUP_TRANSPORT.json')
assert val['setup_transport']['initial_task_exit_code'] == 1
assert val['setup_transport']['repair_task_exit_code'] == 0
assert val['existing_private_name_tooling'] == read('EXISTING_PRIVATE_TOOLING.json')
evidence = ['VALIDATION.json', 'DAG_SUMMARY.json', 'AXIOMS.json', 'NEW_OBJECT_IDENTITIES.json',
            'IMPORT_IDENTITY.json', 'PRIOR_IMPORT_BINDING.json', 'SETUP.json',
            'declaration-dag.json.gz', 'COST_FRONTIER.md', 'SETUP_TRANSPORT.json',
            'EXISTING_PRIVATE_TOOLING.json', rejected['file'], 'attempts/attempt1/REJECTION.json']
report = {
    'status': 'PASS_SOURCE_AUDIT_BOUND_TO_ACTUAL_STRICT_KERNEL_DAG_AXIOM_IMPORT_EVIDENCE',
    'date_asia_shanghai': '2026-12-08', 'baseline_commit': baseline,
    'postprocess_task_id': '2de97cc49b68410f92e1d7a610018691',
    'source_audit': {**ai, 'original_bytes_preserved': True,
                     'historical_status': audit['status'],
                     'historical_pending_field_completed_by': 'SCOPE_VALIDATION_BINDING.json'},
    'source_audit_input_bindings': inputs,
    'source_reviews': {'finite_pass_count': 32, 'source_math_pass_count': 9, 'issues': []},
    'evidence_identities': [identity(p / name) for name in evidence],
    'source_object_bindings': bindings,
    'compiled_evidence': {
        'six_strict_kernel_phases_exit_zero': True,
        'task_id': val['numeric_geometry_acceptance_task_id'],
        'project_DAG_nodes': 1423, 'new_numeric_root_project_nodes': 602,
        'required_new_numeric_suppliers_reachable': 24, 'six_roots': roots,
        'root_axioms': {root: axioms[root] for root in roots}, 'standard_axioms_only': True,
        'independent_auditor_direct_leaf_suppliers': auditor_reuse,
        'raw_region_required_reachable': dag['raw_region_required_reachable'],
        'point_endpoint_dependencies': dag['point_endpoint_dependencies'],
        'point_endpoint_axioms': {root: axioms[root] for root in point_roots},
        'imported_project_objects': 84, 'prior_import_pins_matched': 82,
        'method': 'Bind the already successful source/compiled reports and three actual source/object pairs; no old-object recompile or repeated declaration expansion.'},
    'archive_restore_publication_gate': {
        'recorded_separately_after_this_binding': 'CHECKPOINT.json',
        'publication_requires_status': 'DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS',
        'publication_requires_all_checkpoint_phases_exit_zero': True,
        'publication_requires_restored_new_objects': 3,
        'publication_requires_actual_import_hashes_matched': 84,
        'shared_prior_imports': 82, 'standalone_complete_environment': False,
        'archive_or_checkpoint_hash_bound_here': False,
        'publication_or_restoration_claimed_by_this_binding': False},
    'terminal_delta': {'new_unique_numeric_ids': [11], 'remaining_actual_DFS_integrals': 11296,
                       'next_source_id': 17, 'next_source_gate_reviewed': False,
                       'F031': 'OPEN', 'F037': 'OPEN', 'new_gap_point_certificates': 2,
                       'new_gap_point_tables': 0,
                       'new_original_frozen_formula_closures': 0,
                       'new_S1_terminal_formula_closures': 0, 'new_geometric_coverage': 0},
    'failed_attempt_preserved': rejected,
    'setup_transport_repair_preserved': val['setup_transport'],
    'binding_script': identity(Path(__file__).resolve()),
}
assert identity(p / 'SCOPE_AUDIT.json') == ai
dst = p / 'SCOPE_VALIDATION_BINDING.json'
dst.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'status': report['status'], **identity(dst)}))
