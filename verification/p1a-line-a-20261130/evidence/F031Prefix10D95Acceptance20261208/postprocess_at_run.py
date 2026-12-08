import pathlib, json, hashlib, gzip, re, subprocess

p = pathlib.Path(__file__).resolve().parent
raw_names = ['ROW6_NUMERIC_3_VALIDATION.json', 'PREFIX10_GEOMETRY_ACCEPTANCE_2_VALIDATION.json']
phases = []
for name in raw_names:
    phases += [dict(x, raw_log_file=name) for x in json.loads((p / name).read_text())['phases']]
assert len(phases) == 6 and all(x['exit_code'] == 0 for x in phases)
dag_path = p / 'src/declaration-dag.json'
d = json.loads(dag_path.read_text())
nodes = {x['name']: x for x in d['nodes']}
numeric = 'ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95.'
geometry = 'ImbalancedChen.P4AOriginalCompactPrefix10Split.'
root = geometry + 'originalCompactThird_le_prefix10_add_fixed_dfs_drop10'

def closure(root_name):
    seen, todo = set(), [root_name]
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
need = [numeric + 'actual_d95_le', numeric + 'originalRow6_numeric',
        geometry + 'fixedRows_drop9_take1',
        geometry + 'fixedRows_drop9_eq_row6_append_drop10',
        geometry + 'row6Integral_eq_fixed_dfs_slice',
        geometry + 'fixed_dfs_drop9_integrals_eq_row6_add_drop10',
        'ImbalancedChen.P4AOriginalCompactPrefix9Split.originalCompactThird_le_prefix9_add_fixed_dfs_drop9',
        'ImbalancedChen.P4AOriginalCompactConcretePartition.originalCompactThird_eq_fixed_dfs_integrals']
for suffix in ['.diagonal_half_proxy_sound', '.outer_rounding_sound', '.integral_boxWeight',
               '.antitoneOn_actualSieveGap', '.thirdTailLowerFactor_difference', '.actual_kernel_le_proxy']:
    need.append(unique_suffix(suffix))
required = {name: name in seen for name in need}
assert all(required.values()), required

# Audit reuse starting at the new point root itself. Reachability from the final
# bound alone would also see old suppliers through the already accepted prefix9.
point_root = numeric + 'actual_d95_le'
point_seen = closure(point_root)
point_need = [numeric + 'd95_endpoint', numeric + 'd95_error']
for suffix in ['.D10DyadicListCertificate.all_cells', '.D10DyadicListCertificate.eval_one',
               '.D10DyadicListCertificate.finiteGood', '.D10DyadicListCertificate.row',
               '.D10DyadicListCertificate.err', '.D10DyadicListCertificate.scale',
               '.D10DyadicListCertificate.scaledSource', '.actualSieveGap_eq_source']:
    point_need.append(unique_suffix(suffix))
point_required = {name: name in point_seen for name in point_need}
assert all(point_required.values()), point_required
leaf_consumes_point = point_root in closure(numeric + 'originalRow6_numeric')
assert leaf_consumes_point
exact_root = geometry + 'originalCompactThird_eq_prefix10_add_fixed_dfs_drop10'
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
assert len(d['roots']) == 6
for name in d['roots']:
    assert name in axioms and set(axioms[name]) <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms.get(name))
blob = gzip.compress(dag_path.read_bytes(), mtime=0)
(p / 'declaration-dag.json.gz').write_bytes(blob)
summary = {
    'roots': d['roots'], 'project_node_count': len(nodes), 'project_axioms': axiom_nodes,
    'final_bound_root': root, 'final_root_project_nodes': len(set(nodes) & seen),
    'required_reachable_from_final_bound': required, 'forbidden_reachable': forbidden,
    'new_point_root': point_root, 'new_point_root_project_nodes': len(set(nodes) & point_seen),
    'required_reachable_from_new_point_root': point_required,
    'new_leaf_consumes_new_point_root': leaf_consumes_point,
    'exact_prefix10_equality_independently_audited': exact_root,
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
assert len(objs) == 80 and sum(x['prior_round_pin_match'] is True for x in objs) == 78
imports = {
    'count': len(objs), 'bytes': sum(x['bytes'] for x in objs),
    'prior_round_pins_matched': sum(x['prior_round_pin_match'] is True for x in objs),
    'prior_round_pin_mismatches': [], 'new_imported_modules': [x['module'] for x in objs if x['new_this_round']],
    'project_objects': objs, 'ordered_lean_path': (p / 'lean-path.txt').read_text().strip().split(':'),
}
(p / 'IMPORT_IDENTITY.json').write_text(json.dumps(imports, indent=2) + '\n')
new = []
for module in ['ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95',
               'ImbalancedChen.P4AOriginalCompactPrefix10Split', 'Prefix10Acceptance']:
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
rejected = []
for filename, task in [('ROW6_NUMERIC_1_VALIDATION.json', 'ccdff52287bf41b9a7f7764c3b9d1589'),
                       ('ROW6_NUMERIC_2_VALIDATION.json', '62bb28e77d9543d7978fb7b31dd0dc3f'),
                       ('PREFIX10_GEOMETRY_ACCEPTANCE_1_VALIDATION.json', '56c1aeec554c4af9acf837eaed3d131e')]:
    raw = (p / filename).read_bytes()
    attempts = json.loads(raw)['phases']
    assert attempts and all(x['exit_code'] != 0 and x['object_bytes'] == 0 for x in attempts)
    rejected.append({'file': filename, 'sha256': hashlib.sha256(raw).hexdigest(), 'task_id': task,
                     'source_sha256': attempts[0]['source_sha256'], 'seconds': sum(x['seconds'] for x in attempts),
                     'accepted': False, 'object_bytes': 0})
setup = json.loads((p / 'SETUP.json').read_text())
versions = {}
for package, expected in [('mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
                          ('goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
    directory = pathlib.Path('/workspace/goldbach-line-a/.lake/packages') / package
    actual = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'], text=True).strip()
    assert actual == expected, (package, actual)
    versions[package + '_revision'] = actual
tool_root = pathlib.Path('/workspace/goldbach-line-a/.lake/packages/batteries')
tool_obj = tool_root / '.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean'
tool_src = tool_root / 'Batteries/Tactic/OpenPrivate.lean'
assert hashlib.sha256(tool_obj.read_bytes()).hexdigest() == '3d1255588048305e6d7e97e3578d0a8c3a4a9e679a4dc54d06077090ca267b21'
assert hashlib.sha256(tool_src.read_bytes()).hexdigest() == 'a7258d60e4d27e4599bb1247dd742b01de5fd933e328a19d118e68af7e5ff4dc'
tool_files = [tool_src] + sorted(tool_obj.parent.glob('OpenPrivate.olean*'))
tooling = {'module': 'Batteries.Tactic.OpenPrivate', 'existing_tooling_rebuilt': False,
           'local_scoped_names_only': True, 'new_exported_private_aliases': 0,
           'files': [{'path': str(f), 'bytes': f.stat().st_size,
                      'sha256': hashlib.sha256(f.read_bytes()).hexdigest()} for f in tool_files]}
report = {
    'status': 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW6_D95_AND_PREFIX10_CONSUMERS',
    'date': '2026-12-08', 'timezone': 'Asia/Shanghai', 'repository': 'UyNewNas/goldbach-formalization',
    'branch': 'codex/p1a-line-a-20261130', 'source_parent_commit': setup['source_parent_commit'],
    'compiler': setup['compiler'], **versions,
    'active_phase': 'S1 b=3/4', 'formula': 'F031', 'downstream_root': 'F037 actual density',
    'workroot': str(p), 'phases': brief, 'total_phase_seconds': round(sum(x['seconds'] for x in phases), 3),
    'dag': summary, 'axioms': axioms,
    'imports': {k: v for k, v in imports.items() if k not in ['project_objects', 'ordered_lean_path']},
    'new_objects': new, 'existing_private_name_tooling': tooling,
    'numeric_task_id': 'f28dd2df8fd14b61a3d04b70f4915252',
    'geometry_acceptance_task_id': 'aa4e790f1add41e8ae9e789629cf4d37',
    'rejected_attempts': rejected,
    'private_import_probe': {'task_id': '9c50439232e34e26829649485877a225',
                             'status': 'REJECTED_IMPORT_ALL_IN_LEGACY_MODULE', 'accepted': False},
    'scope': {
        'same_frozen_source_row': 6, 'covered_trial2_row_ids': [0, 1, 2, 3, 4, 5, 7, 8, 9, 6],
        'new_trial2_row_ids': [6], 'new_numeric_certificates': 1,
        'total_grouped_and_single_certificates_consumed': 3,
        'prior_covered_ids_recounted': False, 'remaining_dfs_integrals': 11298, 'next_source_row_id': 10,
        'new_closed_frozen_formulas': 0, 'new_closed_s1_roots': 0, 'F031': 'OPEN', 'F037': 'OPEN',
        'new_grid_jobs': 0, 'old_supplier_rebuilds': 0, 'four_actual_cost_imports_restored': False,
        'different_3d_forest_counts_combined': False, 'new_geometric_coverage': 0, 'B_C_G19_modified': False,
        'frozen_formula_changed': False, 'new_external_mathematical_input': False,
        'S2_b_0_74816865_changed': False,
    },
    'github_release_uploaded': False,
}
(p / 'VALIDATION.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k not in ['phases', 'axioms']}, indent=2))
