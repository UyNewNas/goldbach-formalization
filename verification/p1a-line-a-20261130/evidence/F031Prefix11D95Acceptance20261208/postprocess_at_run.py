import pathlib, json, hashlib, gzip, re, subprocess

p = pathlib.Path(__file__).resolve().parent
raw_names = ['ROW10_PREFIX11_ACCEPTANCE_1_VALIDATION.json']
phases = []
for name in raw_names:
    phases += [dict(x, raw_log_file=name) for x in json.loads((p / name).read_text())['phases']]
modules = ['ImbalancedChen.P2OriginalCompactPrimitive2DRow10D95',
           'ImbalancedChen.P4AOriginalCompactPrefix11Split', 'Prefix11Acceptance']
assert len(phases) == 6 and all(x['exit_code'] == 0 for x in phases)
assert {(x['module'], x['phase']) for x in phases} == {
    (module, phase) for module in modules for phase in ['strict', 'kernel']}
dag_path = p / 'src/declaration-dag.json'
d = json.loads(dag_path.read_text())
nodes = {x['name']: x for x in d['nodes']}
numeric = modules[0] + '.'
geometry = modules[1] + '.'
old_numeric = 'ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95.'
root = geometry + 'originalCompactThird_le_prefix11_add_fixed_dfs_drop11'
numeric_root = numeric + 'originalRow10_numeric'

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
    matches = [name for name in nodes if name.endswith(suffix)]
    assert len(matches) == 1, (suffix, matches)
    return matches[0]

seen = closure(root)
need = [numeric_root,
        geometry + 'fixedRows_drop10_take1',
        geometry + 'fixedRows_drop10_eq_row10_append_drop11',
        geometry + 'row10Integral_eq_fixed_dfs_slice',
        geometry + 'fixed_dfs_drop10_integrals_eq_row10_add_drop11',
        'ImbalancedChen.P4AOriginalCompactPrefix10Split.originalCompactThird_le_prefix10_add_fixed_dfs_drop10',
        'ImbalancedChen.P4AOriginalCompactConcretePartition.originalCompactThird_eq_fixed_dfs_integrals']
for suffix in ['.outer_rounding_sound', '.integral_boxWeight', '.antitoneOn_actualSieveGap',
               '.thirdTailLowerFactor_difference', '.actual_kernel_le_proxy']:
    need.append(unique_suffix(suffix))
required = {name: name in seen for name in need}
assert all(required.values()), required

# This check starts at the new numeric proof itself. The same old suppliers
# appearing somewhere through prefix10 alone would not establish this reuse.
numeric_seen = closure(numeric_root)
numeric_need = [old_numeric + 'actual_d95_le', old_numeric + 'row6LogWidth_values',
                old_numeric + 'row6Inner_literal', numeric + 'row10LogWidth_values',
                numeric + 'row10Leaf_literal']
for suffix in ['.outer_rounding_sound', '.integral_boxWeight', '.antitoneOn_actualSieveGap',
               '.thirdTailLowerFactor_difference', '.actual_kernel_le_proxy']:
    numeric_need.append(unique_suffix(suffix))
numeric_required = {name: name in numeric_seen for name in numeric_need}
assert all(numeric_required.values()), numeric_required
exact_root = geometry + 'originalCompactThird_eq_prefix11_add_fixed_dfs_drop11'
assert exact_root in d['roots'] and exact_root in nodes
axiom_nodes = [name for name, item in nodes.items() if item['kind'] == 'axiom']
assert not axiom_nodes
all_edges = set(nodes)
for item in nodes.values():
    all_edges.update(item['type_edges'] + item['value_edges'])
forbidden = sorted(name for name in all_edges
                   if any(word in name for word in ['sorryAx', 'ofReduceBool', 'trustCompiler', 'native_decide']))
assert not forbidden
logs = '\n'.join(x['log'] for x in phases if x['phase'] == 'strict')
axioms = {name: sorted(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*', vals))
          for name, vals in re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", logs, re.S)}
for name in re.findall(r"'([^']+)' does not depend on any axioms", logs):
    axioms[name] = []
assert len(d['roots']) == 5
for name in d['roots']:
    assert name in axioms and set(axioms[name]) <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms.get(name))
assert all(set(values) <= {'propext', 'Classical.choice', 'Quot.sound'} for values in axioms.values())
blob = gzip.compress(dag_path.read_bytes(), mtime=0)
(p / 'declaration-dag.json.gz').write_bytes(blob)
summary = {
    'roots': d['roots'], 'project_node_count': len(nodes), 'project_axioms': axiom_nodes,
    'final_bound_root': root, 'final_root_project_nodes': len(set(nodes) & seen),
    'required_reachable_from_final_bound': required, 'forbidden_reachable': forbidden,
    'new_numeric_root': numeric_root, 'new_numeric_root_project_nodes': len(set(nodes) & numeric_seen),
    'required_reachable_from_new_numeric_root': numeric_required,
    'exact_prefix11_equality_independently_audited': exact_root,
    'dag_gzip_sha256': hashlib.sha256(blob).hexdigest(), 'dag_gzip_bytes': len(blob),
}
(p / 'DAG_SUMMARY.json').write_text(json.dumps(summary, indent=2) + '\n')
(p / 'AXIOMS.json').write_text(json.dumps(axioms, indent=2) + '\n')
old = {x['module']: x for x in json.loads((p / 'PRIOR_IMPORT_BINDING.json').read_text())['objects']}
objs = []
for module in d['import_modules']:
    if not module.startswith('ImbalancedChen.'):
        continue
    f = (p / 'lib' / pathlib.Path(*module.split('.'))).with_suffix('.olean')
    bb = f.read_bytes()
    h = hashlib.sha256(bb).hexdigest()
    prior = old.get(module)
    if prior:
        assert prior['sha256'] == h, (module, 'prior pin mismatch')
    objs.append({'module': module, 'path': str(f), 'resolved': str(f.resolve()), 'bytes': len(bb),
                 'sha256': h, 'prior_round_pin_match': True if prior else None, 'new_this_round': prior is None})
assert len(objs) == 82 and sum(x['prior_round_pin_match'] is True for x in objs) == 80
imports = {
    'count': len(objs), 'bytes': sum(x['bytes'] for x in objs),
    'prior_round_pins_matched': sum(x['prior_round_pin_match'] is True for x in objs),
    'prior_round_pin_mismatches': [], 'new_imported_modules': [x['module'] for x in objs if x['new_this_round']],
    'project_objects': objs, 'ordered_lean_path': (p / 'lean-path.txt').read_text().strip().split(':'),
}
(p / 'IMPORT_IDENTITY.json').write_text(json.dumps(imports, indent=2) + '\n')
new = []
for module in modules:
    rel = pathlib.Path(*module.split('.'))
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
    brief.append({k: phase[k] for k in ['module', 'phase', 'exit_code', 'seconds', 'source_sha256', 'object_sha256', 'object_bytes', 'command', 'cwd', 'raw_log_file']} |
                 {'max_rss_kib': int(rss.group(1)), 'log_bytes': len(phase['log'].encode()),
                  'log_sha256': hashlib.sha256(phase['log'].encode()).hexdigest()})
setup = json.loads((p / 'SETUP.json').read_text())
versions = {}
for package, expected in [('mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
                          ('goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
    directory = pathlib.Path('/workspace/goldbach-line-a/.lake/packages') / package
    actual = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'], text=True).strip()
    assert actual == expected, (package, actual)
    versions[package + '_revision'] = actual
report = {
    'status': 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW10_D95_AND_PREFIX11_CONSUMERS',
    'date': '2026-12-08', 'timezone': 'Asia/Shanghai', 'repository': 'UyNewNas/goldbach-formalization',
    'branch': 'codex/p1a-line-a-20261130', 'source_parent_commit': setup['source_parent_commit'],
    'compiler': setup['compiler'], **versions,
    'active_phase': 'S1 b=3/4', 'formula': 'F031', 'downstream_root': 'F037 actual density',
    'workroot': str(p), 'phases': brief, 'total_phase_seconds': round(sum(x['seconds'] for x in phases), 3),
    'dag': summary, 'axioms': axioms,
    'imports': {k: v for k, v in imports.items() if k not in ['project_objects', 'ordered_lean_path']},
    'new_objects': new, 'rejected_attempts': [],
    'numeric_geometry_acceptance_task_id': '03a87365fda8473d936d8580aa0c04f5',
    'scope': {
        'same_frozen_source_row': 10, 'covered_trial2_row_ids': [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10],
        'new_trial2_row_ids': [10], 'new_numeric_certificates': 1, 'new_gap_point_certificates': 0,
        'total_grouped_and_single_certificates_consumed': 4,
        'prior_covered_ids_recounted': False, 'remaining_dfs_integrals': 11297, 'next_source_row_id': 11,
        'new_closed_frozen_formulas': 0, 'new_closed_s1_roots': 0, 'F031': 'OPEN', 'F037': 'OPEN',
        'new_grid_jobs': 0, 'old_supplier_rebuilds': 0, 'four_actual_cost_imports_restored': False,
        'different_3d_forest_counts_combined': False, 'new_geometric_coverage': 0, 'B_C_G19_modified': False,
        'frozen_formula_changed': False, 'new_external_mathematical_input': False,
        'S2_b_0_74816865_changed': False, 'next_id11_D95_gate_valid': False,
    },
    'github_release_uploaded': False,
}
(p / 'VALIDATION.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k not in ['phases', 'axioms']}, indent=2))
