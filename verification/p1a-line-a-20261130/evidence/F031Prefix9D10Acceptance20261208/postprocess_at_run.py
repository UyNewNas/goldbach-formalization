import pathlib, json, hashlib, gzip, re, subprocess

p = pathlib.Path(__file__).resolve().parent
raw_names = ['NEXT3_NUMERIC_1_VALIDATION.json', 'PREFIX9_GEOMETRY_ACCEPTANCE_1_VALIDATION.json']
phases = []
for name in raw_names:
    for phase in json.loads((p / name).read_text())['phases']:
        phases.append(dict(phase, raw_log_file=name))
assert len(phases) == 6 and all(x['exit_code'] == 0 for x in phases)
dag_path = p / 'src/declaration-dag.json'
d = json.loads(dag_path.read_text())
nodes = {x['name']: x for x in d['nodes']}
root = 'ImbalancedChen.P4AOriginalCompactPrefix9Split.originalCompactThird_le_prefix9_add_fixed_dfs_drop9'
seen, todo = set(), [root]
while todo:
    n = todo.pop()
    if n in seen:
        continue
    seen.add(n)
    if n in nodes:
        todo.extend(nodes[n]['type_edges'] + nodes[n]['value_edges'])
need = [
    'ImbalancedChen.P2OriginalCompactPrimitive2DNext3D10.originalNext3_numeric',
    'ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10.originalPrefix6_numeric',
    'ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10.prefix6LogWidth_values',
    'ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10.prefix6Inner_literal',
    'ImbalancedChen.P4AOriginalCompactPrefix9Split.next3_pathBounds',
    'ImbalancedChen.P4AOriginalCompactPrefix9Split.fixedRows_drop6_take3',
    'ImbalancedChen.P4AOriginalCompactPrefix9Split.fixedRows_drop6_eq_next3_append_drop9',
    'ImbalancedChen.P4AOriginalCompactPrefix9Split.next3Integral_eq_fixed_dfs_slice',
    'ImbalancedChen.P4AOriginalCompactPrefix9Split.prefix6Remainder_eq_next3_add_fixed_dfs_drop9',
    'ImbalancedChen.P4AOriginalCompactPrefix9Split.originalCompactThird_eq_prefix9_add_fixed_dfs_drop9',
    'ImbalancedChen.P4AOriginalCompactConcretePartition.originalCompactThird_eq_fixed_dfs_integrals',
    'ImbalancedChen.P4AOriginalCompactIntegerPartition.closedLeaves_eq_map_pathBounds',
    'ImbalancedChen.OriginalThirdCompactPartitionSourceOnly.integral_eq_sum_closedLeaves',
    'ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.actual_d10_le',
]
for suffix in ['.outer_rounding_sound', '.integral_boxWeight', '.antitoneOn_actualSieveGap',
               '.thirdTailLowerFactor_difference', '.actual_kernel_le_proxy']:
    matches = [n for n in nodes if n.endswith(suffix)]
    assert len(matches) == 1, (suffix, matches)
    need += matches
required = {n: n in seen for n in need}
assert all(required.values()), required
axiom_nodes = [n for n, x in nodes.items() if x['kind'] == 'axiom']
assert not axiom_nodes
all_edges = set(nodes)
for n in nodes.values():
    all_edges.update(n['type_edges'] + n['value_edges'])
forbidden = [n for n in all_edges if any(x in n for x in ['sorryAx', 'ofReduceBool', 'trustCompiler', 'native_decide'])]
assert not forbidden
logs = '\n'.join(x['log'] for x in phases if x['phase'] == 'strict')
axioms = {n: sorted(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*', vals))
          for n, vals in re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", logs, re.S)}
for n in re.findall(r"'([^']+)' does not depend on any axioms", logs):
    axioms[n] = []
assert len(d['roots']) == 5
for r in d['roots']:
    assert r in axioms and set(axioms[r]) <= {'propext', 'Classical.choice', 'Quot.sound'}, (r, axioms.get(r))
blob = gzip.compress(dag_path.read_bytes(), mtime=0)
(p / 'declaration-dag.json.gz').write_bytes(blob)
summary = {
    'roots': d['roots'], 'project_node_count': len(nodes), 'project_axioms': axiom_nodes,
    'final_bound_root': root, 'final_root_project_nodes': len(set(nodes) & seen),
    'required_reachable_from_final_bound': required, 'forbidden_reachable': forbidden,
    'dag_gzip_sha256': hashlib.sha256(blob).hexdigest(), 'dag_gzip_bytes': len(blob),
}
(p / 'DAG_SUMMARY.json').write_text(json.dumps(summary, indent=2) + '\n')
(p / 'AXIOMS.json').write_text(json.dumps(axioms, indent=2) + '\n')
old = {x['module']: x for x in json.loads((p / 'PRIOR_IMPORT_BINDING.json').read_text())['objects']}
objs = []
for m in d['import_modules']:
    if not m.startswith('ImbalancedChen.'):
        continue
    f = (p / 'lib' / pathlib.Path(*m.split('.'))).with_suffix('.olean')
    bb = f.read_bytes()
    h = hashlib.sha256(bb).hexdigest()
    prior = old.get(m)
    if prior:
        assert prior['sha256'] == h, (m, 'prior pin mismatch')
    objs.append({'module': m, 'path': str(f), 'resolved': str(f.resolve()), 'bytes': len(bb),
                 'sha256': h, 'prior_round_pin_match': True if prior else None, 'new_this_round': prior is None})
assert len(objs) == 78 and sum(x['prior_round_pin_match'] is True for x in objs) == 76
imports = {
    'count': len(objs), 'bytes': sum(x['bytes'] for x in objs),
    'prior_round_pins_matched': sum(x['prior_round_pin_match'] is True for x in objs),
    'prior_round_pin_mismatches': [], 'new_imported_modules': [x['module'] for x in objs if x['new_this_round']],
    'project_objects': objs, 'ordered_lean_path': (p / 'lean-path.txt').read_text().strip().split(':'),
}
(p / 'IMPORT_IDENTITY.json').write_text(json.dumps(imports, indent=2) + '\n')
new = []
for m in ['ImbalancedChen.P2OriginalCompactPrimitive2DNext3D10', 'ImbalancedChen.P4AOriginalCompactPrefix9Split', 'Prefix9Acceptance']:
    rel = pathlib.Path(*m.split('.'))
    src, obj = (p / 'src' / rel).with_suffix('.lean'), (p / 'lib' / rel).with_suffix('.olean')
    assert obj.is_file() and not obj.is_symlink()
    new.append({'module': m, 'source_bytes': src.stat().st_size, 'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest(),
                'object_bytes': obj.stat().st_size, 'object_sha256': hashlib.sha256(obj.read_bytes()).hexdigest(), 'ordinary_file': True})
(p / 'NEW_OBJECT_IDENTITIES.json').write_text(json.dumps(new, indent=2) + '\n')
brief = []
for x in phases:
    rss = re.search(r'Maximum resident set size \(kbytes\): (\d+)', x['metric_text'])
    brief.append({k: x[k] for k in ['module', 'phase', 'exit_code', 'seconds', 'source_sha256', 'object_sha256', 'object_bytes', 'command', 'cwd', 'raw_log_file']} |
                 {'max_rss_kib': int(rss.group(1)), 'log_bytes': len(x['log'].encode()), 'log_sha256': hashlib.sha256(x['log'].encode()).hexdigest()})
setup = json.loads((p / 'SETUP.json').read_text())
versions = {}
for package, expected in [('mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'), ('goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
    directory = pathlib.Path('/workspace/goldbach-line-a/.lake/packages') / package
    actual = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'], text=True).strip()
    assert actual == expected, (package, actual)
    versions[package + '_revision'] = actual
report = {
    'status': 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_NEXT3_AND_PREFIX9_CONSUMERS',
    'date': '2026-12-08', 'timezone': 'Asia/Shanghai', 'repository': 'UyNewNas/goldbach-formalization',
    'branch': 'codex/p1a-line-a-20261130', 'source_parent_commit': setup['source_parent_commit'],
    'compiler': setup['compiler'], **versions,
    'active_phase': 'S1 b=3/4', 'formula': 'F031', 'downstream_root': 'F037 actual density',
    'workroot': str(p), 'phases': brief, 'total_phase_seconds': round(sum(x['seconds'] for x in phases), 3),
    'dag': summary, 'axioms': axioms,
    'imports': {k: v for k, v in imports.items() if k not in ['project_objects', 'ordered_lean_path']}, 'new_objects': new,
    'numeric_task_id': '853aa24fd5a244359090017e394736fe',
    'geometry_acceptance_task_id': 'e7620724972142aeb17e3c0379ae9771',
    'scope': {
        'same_frozen_ref': 6, 'covered_trial2_row_ids': [0, 1, 2, 3, 4, 5, 7, 8, 9],
        'new_trial2_row_ids': [7, 8, 9], 'new_numeric_certificates': 1, 'total_grouped_certificates_consumed': 2,
        'prior_covered_ids_recounted': False, 'remaining_dfs_integrals': 11299, 'next_source_row_id': 6,
        'new_closed_frozen_formulas': 0, 'new_closed_s1_roots': 0, 'F031': 'OPEN', 'F037': 'OPEN',
        'new_grid_jobs': 0, 'old_supplier_rebuilds': 0, 'four_actual_cost_imports_restored': False,
        'different_3d_forest_counts_combined': False, 'new_geometric_coverage': 0, 'B_C_G19_modified': False,
        'frozen_formula_changed': False, 'new_external_input': False,
    },
    'github_release_uploaded': False,
}
(p / 'VALIDATION.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k not in ['phases', 'axioms']}, indent=2))
