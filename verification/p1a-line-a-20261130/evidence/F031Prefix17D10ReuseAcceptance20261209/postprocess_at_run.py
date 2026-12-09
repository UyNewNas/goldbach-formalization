from pathlib import Path
import json, hashlib, gzip, re, subprocess, sys

p = Path(__file__).resolve().parent
assert len(sys.argv) == 3, 'postprocess.py ACCEPTANCE_LABEL ACTUAL_TASK_ID'
label, task_id = sys.argv[1:]
raw_name = label + '_VALIDATION.json'
raw = json.loads((p / raw_name).read_text())
phases = [dict(x, raw_log_file=raw_name) for x in raw['phases']]
modules = ['ImbalancedChen.P2OriginalCompactPrimitive2DRow54D10',
           'ImbalancedChen.P4AOriginalCompactPrefix17Split', 'Prefix17Acceptance']
assert len(phases) == 6 and all(x['exit_code'] == 0 for x in phases)
assert {(x['module'], x['phase']) for x in phases} == {
    (module, phase) for module in modules for phase in ['strict', 'kernel']}
rejected_attempts = json.loads((p / 'REJECTED_ATTEMPTS.json').read_text()) if (p / 'REJECTED_ATTEMPTS.json').is_file() else []
for failed in rejected_attempts:
    bb = (p / failed['file']).read_bytes()
    assert hashlib.sha256(bb).hexdigest() == failed['sha256']
    record = json.loads(bb)
    assert any(x['exit_code'] != 0 for x in record['phases'])
    assert failed['accepted'] is False and failed['accepted_coverage_delta'] == 0
    assert hashlib.sha256((p / failed['source_snapshot']).read_bytes()).hexdigest() == failed['source_sha256']

dag_path = p / 'src/declaration-dag.json'
d = json.loads(dag_path.read_text())
nodes = {x['name']: x for x in d['nodes']}
assert len(nodes) == d['project_node_count']
num, geo = modules[0] + '.', modules[1] + '.'
roots = [num + 'originalRow54_numeric', geo + 'row54Integral_eq_fixed_dfs_slice',
         geo + 'prefix17Integral_eq_fixed_dfs_take17',
         geo + 'originalCompactThird_eq_prefix17_add_fixed_dfs_drop17',
         geo + 'originalCompactThird_le_prefix17_add_fixed_dfs_drop17']
assert d['roots'] == roots

def closure(start):
    seen, todo = set(), [start]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if name in nodes:
            todo.extend(nodes[name]['type_edges'] + nodes[name]['value_edges'])
    return seen

def unique_suffix(suffix):
    found = [name for name in nodes if name.endswith(suffix)]
    assert len(found) == 1, (suffix, found)
    return found[0]

seen = closure(roots[-1])
need = [roots[0], geo + 'fixedRows_drop16_take1',
        geo + 'fixedRows_drop16_eq_row54_append_drop17',
        geo + 'row54Integral_eq_fixed_dfs_slice',
        geo + 'fixed_dfs_drop16_integrals_eq_row54_add_drop17',
        'ImbalancedChen.P4AOriginalCompactPrefix16Split.originalCompactThird_le_prefix16_add_fixed_dfs_drop16',
        'ImbalancedChen.P4AOriginalCompactConcretePartition.originalCompactThird_eq_fixed_dfs_integrals']
for suffix in ['.outer_rounding_sound', '.integral_boxWeight', '.antitoneOn_actualSieveGap',
               '.thirdTailLowerFactor_difference', '.actual_kernel_le_proxy']:
    need.append(unique_suffix(suffix))
required = {name: name in seen for name in need}
assert all(required.values()), required
numeric_seen = closure(roots[0])
numeric_need = ['ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.actual_d10_le',
                'ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailInner_literal',
                'ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailLeaf_literal',
                'ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic.logWidth_values',
                num + 'row54_region']
for suffix in ['.row54_cap', '.row54_logX_le', '.row54_logY_le', '.row54_zWidth_le', '.row54_proxy_numeric',
               '.outer_rounding_sound', '.integral_boxWeight', '.boxMass_pos',
               '.antitoneOn_actualSieveGap', '.thirdTailLowerFactor_difference',
               '.actual_kernel_le_proxy', '.actualSieveGap_eq_source',
               '.P2OriginalCompactPrimitive2DLeaf.leaf_eq_slab']:
    numeric_need.append(unique_suffix(suffix))
numeric_required = {name: name in numeric_seen for name in numeric_need}
assert all(numeric_required.values()), numeric_required
old_leaf_roots = sorted(name for name in numeric_seen if name.endswith('.originalLeaf0_numeric') or name.endswith('.originalRow17_numeric') or name.endswith('.originalRow13_numeric') or name.endswith('.originalRow53_numeric') or name.endswith('.originalRow14_numeric'))
assert old_leaf_roots == [], old_leaf_roots
new_endpoint_names = sorted(name for name in nodes if name.startswith(num) and
                            any(x in name for x in ['actual_d10_le', 'actual_d95_le', 'actual_d7_le', 'actual_d9_le']))
assert new_endpoint_names == []
axiom_nodes = [name for name, item in nodes.items() if item['kind'] == 'axiom']
assert axiom_nodes == []
all_edges = set(nodes)
for item in nodes.values():
    all_edges.update(item['type_edges'] + item['value_edges'])
forbidden = sorted(name for name in all_edges if any(word in name for word in
                   ['sorryAx', 'ofReduceBool', 'trustCompiler', 'native_decide']))
assert forbidden == []
logs = '\n'.join(x['log'] for x in phases if x['phase'] == 'strict')
axioms = {name: sorted(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*', vals))
          for name, vals in re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", logs, re.S)}
for name in re.findall(r"'([^']+)' does not depend on any axioms", logs):
    axioms[name] = []
for name in roots:
    assert name in nodes and name in axioms
assert all(set(values) <= {'propext', 'Classical.choice', 'Quot.sound'} for values in axioms.values())
blob = gzip.compress(dag_path.read_bytes(), mtime=0)
(p / 'declaration-dag.json.gz').write_bytes(blob)
summary = {
    'roots': roots, 'project_node_count': len(nodes), 'project_axioms': axiom_nodes,
    'final_bound_root': roots[-1], 'final_root_project_nodes': len(set(nodes) & seen),
    'required_reachable_from_final_bound': required, 'forbidden_reachable': forbidden,
    'new_numeric_root': roots[0], 'new_numeric_root_project_nodes': len(set(nodes) & numeric_seen),
    'required_reachable_from_new_numeric_root': numeric_required,
    'exact_prefix17_equality_independently_audited': roots[-2],
    'old_actual_leaf_numeric_roots_in_new_numeric_closure': old_leaf_roots,
    'new_endpoint_declarations': new_endpoint_names,
    'new_raw_normalization_wrapper_required': False,
    'dag_gzip_sha256': hashlib.sha256(blob).hexdigest(), 'dag_gzip_bytes': len(blob),
}
(p / 'DAG_SUMMARY.json').write_text(json.dumps(summary, indent=2) + '\n')
(p / 'AXIOMS.json').write_text(json.dumps(axioms, indent=2) + '\n')
old = {x['module']: x for x in json.loads((p / 'PRIOR_IMPORT_BINDING.json').read_text())['objects']}
objs = []
for module in d['import_modules']:
    if not module.startswith('ImbalancedChen.'):
        continue
    f = (p / 'lib' / Path(*module.split('.'))).with_suffix('.olean')
    bb = f.read_bytes()
    h = hashlib.sha256(bb).hexdigest()
    prior = old.get(module)
    if prior:
        assert prior['sha256'] == h and prior['bytes'] == len(bb), (module, 'prior pin mismatch')
    objs.append({'module': module, 'path': str(f), 'resolved': str(f.resolve()), 'bytes': len(bb),
                 'sha256': h, 'prior_round_pin_match': True if prior else None, 'new_this_round': prior is None})
assert len(objs) == 94 and len(old) == 92
assert sum(x['prior_round_pin_match'] is True for x in objs) == 92
assert {x['module'] for x in objs} == set(old) | set(modules[:2])
imports = {
    'count': len(objs), 'bytes': sum(x['bytes'] for x in objs),
    'prior_round_pins_matched': 92, 'prior_round_pin_mismatches': [],
    'new_imported_modules': [x['module'] for x in objs if x['new_this_round']],
    'project_objects': objs, 'ordered_lean_path': (p / 'lean-path.txt').read_text().strip().split(':'),
}
(p / 'IMPORT_IDENTITY.json').write_text(json.dumps(imports, indent=2) + '\n')
new = []
for module in modules:
    rel = Path(*module.split('.'))
    src, obj = (p / 'src' / rel).with_suffix('.lean'), (p / 'lib' / rel).with_suffix('.olean')
    assert obj.is_file() and not obj.is_symlink()
    sh, oh = hashlib.sha256(src.read_bytes()).hexdigest(), hashlib.sha256(obj.read_bytes()).hexdigest()
    for phase in (x for x in phases if x['module'] == module):
        assert phase['source_sha256'] == sh and phase['object_sha256'] == oh
    new.append({'module': module, 'source_bytes': src.stat().st_size, 'source_sha256': sh,
                'object_bytes': obj.stat().st_size, 'object_sha256': oh, 'ordinary_file': True})
(p / 'NEW_OBJECT_IDENTITIES.json').write_text(json.dumps(new, indent=2) + '\n')
brief = []
for phase in phases:
    rss = re.search(r'Maximum resident set size \(kbytes\): (\d+)', phase['metric_text'])
    assert rss
    brief.append({k: phase[k] for k in ['module', 'phase', 'exit_code', 'seconds', 'source_sha256',
                  'object_sha256', 'object_bytes', 'command', 'cwd', 'raw_log_file']} |
                 {'max_rss_kib': int(rss.group(1)), 'log_bytes': len(phase['log'].encode()),
                  'log_sha256': hashlib.sha256(phase['log'].encode()).hexdigest()})
setup = json.loads((p / 'SETUP.json').read_text())
versions = {}
for package, expected in [('mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
                          ('goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
    directory = Path('/workspace/goldbach-line-a/.lake/packages') / package
    actual = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'], text=True).strip()
    assert actual == expected, (package, actual)
    versions[package + '_revision'] = actual
report = {
    'status': 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW54_D10_REUSE_AND_PREFIX17_CONSUMERS',
    'date': '2026-12-09', 'timezone': 'Asia/Shanghai', 'repository': 'UyNewNas/goldbach-formalization',
    'branch': 'codex/p1a-line-a-20261130', 'source_parent_commit': setup['source_parent_commit'],
    'compiler': setup['compiler'], **versions,
    'active_phase': 'S1 b=3/4', 'formula': 'F031', 'downstream_root': 'F037 actual density',
    'workroot': str(p), 'phases': brief, 'total_phase_seconds': round(sum(x['seconds'] for x in phases), 3),
    'dag': summary, 'axioms': axioms,
    'imports': {k: v for k, v in imports.items() if k not in ['project_objects', 'ordered_lean_path']},
    'new_objects': new, 'rejected_attempts': rejected_attempts,
    'compile_phase_seconds_including_rejected_attempts': round(sum(x['seconds'] for x in phases) +
       sum(x['seconds'] for x in rejected_attempts), 3),
    'numeric_geometry_acceptance_task_id': task_id,
    'existing_private_name_tooling': json.loads((p / 'EXISTING_PRIVATE_TOOLING.json').read_text()),
    'setup_transport': json.loads((p / 'SETUP_TRANSPORT.json').read_text()),
    'scope': {
        'same_frozen_source_row': 54, 'covered_trial2_row_ids': [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11, 17, 13, 53, 14, 54],
        'new_trial2_row_ids': [54], 'new_numeric_certificates': 1, 'new_gap_point_certificates': 0,
        'new_log_value_certificates': 0, 'new_inner_ceil_certificates': 0, 'new_outer_ceil_certificates': 0,
        'total_grouped_and_single_certificates_consumed': 10,
        'prior_covered_ids_recounted': False, 'remaining_dfs_integrals': 11291, 'next_source_row_id': 15,
        'new_closed_frozen_formulas': 0, 'new_closed_s1_roots': 0, 'F031': 'OPEN', 'F037': 'OPEN',
        'new_grid_jobs': 0, 'new_gap_point_tables': 0, 'old_supplier_rebuilds': 0,
        'four_actual_cost_imports_restored': False, 'different_3d_forest_counts_combined': False,
        'new_geometric_coverage': 0, 'B_C_G19_modified': False, 'frozen_formula_changed': False,
        'new_external_mathematical_input': False, 'S2_b_0_74816865_changed': False,
        'next_id15_gate_reviewed': False, 'actual_off_diagonal_coefficient': 4,
        'old_actual_leaf_integrals_used_as_geometry_coverage': False,
    },
    'github_release_uploaded': False,
}
assert task_id != 'PENDING_ACTUAL_TASK_ID'
(p / 'VALIDATION.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'phase_seconds': report['total_phase_seconds'],
                  'including_rejected_seconds': report['compile_phase_seconds_including_rejected_attempts'],
                  'project_DAG_nodes': len(nodes), 'new_numeric_DAG_nodes': summary['new_numeric_root_project_nodes'],
                  'new_numeric_required_dependencies': len(numeric_required),
                  'independent_roots': len(roots), 'imports': imports['count'],
                  'prior_pins_matched': imports['prior_round_pins_matched'],
                  'dag_gzip_sha256': summary['dag_gzip_sha256']}))
