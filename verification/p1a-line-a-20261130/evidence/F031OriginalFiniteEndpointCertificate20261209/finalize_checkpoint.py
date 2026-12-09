"""Audit and archive the actual ORIGINAL finite-positive certificate endpoint.

Adapted from the accepted F031OriginalFourCostCertificate20261209 finalizer.
Uses the same pinned tools/lean_cache.py; no old dependency or table is rebuilt.
The accepted-label map below is intentionally explicit. Failed attempts are
preserved separately and never contribute proof acceptance or accepted timing.
"""
from pathlib import Path
import gzip
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time


P = Path(__file__).resolve().parent
SOURCE_PARENT = '1ecde459cc9010d9805af755cd9dac0f14b52e56'
PRIOR_IDENTITY_SHA256 = 'f0654a409fbc677ab7d69dbe4d62eede7f23372519144a82d531083a5bb13059'
CACHE_TOOL_SHA256 = '2b13fe9afbd64a12799e0a1dac8b7e501efdd95e0cea20bd72a5d0f719ac6cd5'
ADAPTED_FROM_SHA256 = '4ea2f2217c100247cadeb8d7fa30cd9f4b3f70ce3146144b2c0364e7e772ec94'

NAMES = [
    'ImbalancedChen.P4AOriginalOrdinaryRootCore',
    'ImbalancedChen.P4AOrdinaryRootFirstIntegral',
    'ImbalancedChen.P4AOriginalCertificateFiniteEndpoint',
    'OriginalCertificateFiniteEndpointAudit',
]
ACCEPTED_LABEL = {
    NAMES[0]: 'original-finite-endpoint-01',
    NAMES[1]: 'original-finite-endpoint-01',
    NAMES[2]: 'original-finite-endpoint-03',
    NAMES[3]: 'original-finite-endpoint-03',
}
ROLES = dict(zip(NAMES, [
    'definition_extraction',
    'existing_analytic_identity_reaccepted_with_new_imports',
    'new_actual_finite_consumer',
    'diagnostic',
]))
FINITE_ROOT = NAMES[2] + '.exists_original_certificate_finite_positive_endpoint'
ROOT_IDEAL = NAMES[2] + '.original_root_add_ideal_le_original_positive_sum'
ROOT_IDENTITY = ('ImbalancedChen.P4AOrdinaryRootFirstIntegral20261024zSourceOnly.'
                 'originalOrdinaryRoot_eq_constant_add_originalFirstIntegral')
UNIFORM_APPROX = 'ImbalancedChen.actualExtendedThirdFiniteFunctional_uniform_approx'
U0_ROOT = 'ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_le_baseUpper_sum'
EXPECTED_ROOTS = [ROOT_IDEAL, FINITE_ROOT, ROOT_IDENTITY, UNIFORM_APPROX, U0_ROOT]
ORDINARY_ROOT_DEF = 'ImbalancedChen.P4ASameRhoCompact.originalOrdinaryRoot'
ADDITIONAL_MODULE = 'ImbalancedChen.CurrentUpperEighteenBudget'

# These are the paused/legacy paths, not the accepted primitive/core suppliers.
FORBIDDEN_ROUTE_TOKENS = [
    'P4AOriginalFourPositiveEndpoints', 'P4AActualFinitePositiveEndpoint',
    'P4AActualJointDensitySchedule', 'P4ACompactBaselineLimit',
    'P4AOriginalHistoricalThirdActualRoot', 'P4AOriginalHistoricalThirdAnalyticRoot',
    'P4AOriginalHistoricalThirdOccurrence', 'P4AOriginalHistoricalThirdMajorant',
    'P4AOriginalHistoricalFirstStop', 'Local256', 'old3',
]
FORBIDDEN_PROOF_TOKENS = ['sorryAx', 'ofReduceBool', 'trustCompiler', 'native_decide']
REQUIRED_ACTUAL = [
    ROOT_IDEAL, ROOT_IDENTITY, UNIFORM_APPROX, U0_ROOT, ORDINARY_ROOT_DEF,
    'ImbalancedChen.P2OriginalFirstIntegralEndpointSourceOnly.originalFirstIntegral_le_budget_base_one',
    'ImbalancedChen.P2OriginalFirstIntegralEndpointSourceOnly.originalFirstIntegral_le_selected',
    'ImbalancedChen.P2OriginalFirstIntegralEndpointSourceOnly.polynomial_upper_le_selected',
    'ImbalancedChen.OriginalThirdFiniteReserveSourceOnly.idealFunctional_le_compact_add_Tnew',
    'ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.original_manuscript_tail_integral_le_Tnew',
    'ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_original_certificate',
    'ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.batch_sound',
    'ImbalancedChen.P2OriginalCompactPrimitive2DLeaf.box_sound',
    'ImbalancedChen.P4AOriginalCompactPrefix18Split.originalCompactThird_le_prefix18_add_fixed_dfs_drop18',
    'ImbalancedChen.P4AOriginalCompactConcretePartition.originalCompactThird_eq_fixed_dfs_integrals',
    'ImbalancedChen.P2OriginalCertificateBudget.baseUpper_sum_F031',
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    return json.loads((P / name).read_text())


def write(name, value):
    (P / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def pin_file(path, pin):
    data = path.read_bytes()
    assert len(data) == pin['bytes'] and sha(data) == pin['sha256'], str(path)
    return data


def phase_summary(phase):
    keys = ['label', 'module', 'phase', 'exit_code', 'seconds', 'source_sha256',
            'object_sha256', 'object_bytes']
    return {k: phase[k] for k in keys} | {'log_sha256': sha(phase['log'].encode())}


def has_forbidden_route(name):
    return any(token.lower() in name.lower() for token in FORBIDDEN_ROUTE_TOKENS)


def main():
    setup = read('SETUP.json')
    binding = read('PRIOR_IMPORT_BINDING.json')
    assert setup['source_parent_commit'] == binding['source_parent_commit'] == SOURCE_PARENT
    assert Path(setup['workroot']).resolve() == P
    prior = Path(binding['prior_workroot'])
    prior_identity_bytes = (prior / 'IMPORT_IDENTITY.json').read_bytes()
    assert sha(prior_identity_bytes) == PRIOR_IDENTITY_SHA256
    assert binding['prior_import_identity_sha256'] == PRIOR_IDENTITY_SHA256
    original_pins = {x['module']: x for x in json.loads(prior_identity_bytes)['project_objects']}
    prior_objects = {x['module']: x for x in binding['objects']}
    assert binding['count'] == len(binding['objects']) == len(prior_objects) == 150
    assert set(prior_objects) == set(original_pins)
    for name, pin in prior_objects.items():
        assert pin['sha256'] == original_pins[name]['sha256']
        assert pin['bytes'] == original_pins[name]['bytes']
        pin_file(Path(pin['resolved']), pin)

    extra = read('ADDITIONAL_BORROWED_IMPORT.json')
    assert extra['module'] == ADDITIONAL_MODULE and extra['rebuilt'] is False
    assert ADDITIONAL_MODULE not in prior_objects
    pin_file(Path(extra['resolved']), extra)
    all_borrowed_pins = prior_objects | {ADDITIONAL_MODULE: extra}
    assert sha((P / 'tools/lean_cache.py').read_bytes()) == CACHE_TOOL_SHA256
    assert (P / 'tools/lean_cache.py').read_bytes() == (prior / 'tools/lean_cache.py').read_bytes()

    attempts = []
    for receipt_path in sorted(P.glob('original-finite-endpoint-*_VALIDATION.json')):
        receipt = json.loads(receipt_path.read_text())
        label = receipt['label']
        assert receipt_path.name == label + '_VALIDATION.json'
        attempts.extend(dict(x, label=label) for x in receipt['phases'])
    failed = [phase_summary(x) | {'accepted': False,
              'reason': 'Rejected compile/check phase; see preserved actual log and SOURCE_REPAIR.json',
              'log_tail': x['log'][-6000:]}
              for x in attempts if x['exit_code'] != 0]
    write('FAILED_ATTEMPTS.json', failed)

    phases, new = [], []
    repair = read('SOURCE_REPAIR.json')
    for name in NAMES:
        rel = Path(*name.split('.'))
        source = (P / 'src' / rel).with_suffix('.lean')
        obj = (P / 'lib' / rel).with_suffix('.olean')
        sb, ob = source.read_bytes(), obj.read_bytes()
        assert not source.is_symlink() and not obj.is_symlink(), name
        matched = [x for x in attempts if x['module'] == name and x['label'] == ACCEPTED_LABEL[name]]
        assert len(matched) == 2 and {x['phase'] for x in matched} == {'strict', 'kernel'}, name
        assert all(x['exit_code'] == 0 and x['source_sha256'] == sha(sb)
                   and x['object_sha256'] == sha(ob) and x['object_bytes'] == len(ob)
                   for x in matched), name
        phases.extend(matched)
        new.append(dict(module=name, role=ROLES[name], accepted_label=ACCEPTED_LABEL[name],
                        source_bytes=len(sb), source_sha256=sha(sb), object_bytes=len(ob),
                        object_sha256=sha(ob), ordinary_file=True))
    assert len(phases) == 8
    assert repair['module'] == NAMES[2]
    assert repair['after_sha256'] == new[2]['source_sha256']
    assert repair['new_hypotheses'] == 0
    repair['acceptance'] = 'STRICT_KERNEL_ACCEPTED'
    repair['accepted_label'] = ACCEPTED_LABEL[NAMES[2]]
    write('SOURCE_REPAIR.json', repair)
    write('NEW_OBJECT_IDENTITIES.json', new)
    accepted_keys = {(x['label'], x['module'], x['phase']) for x in phases}
    unselected_success = [phase_summary(x) | {'accepted': False, 'reason': 'Not the explicitly selected accepted phase'}
                          for x in attempts if x['exit_code'] == 0 and
                          (x['label'], x['module'], x['phase']) not in accepted_keys]
    accounting = dict(accepted_labels=ACCEPTED_LABEL, accepted_phase_count=len(phases),
                      rejected_phase_count=len(failed), unselected_successful_phases=unselected_success,
                      accepted_phase_seconds=round(sum(x['seconds'] for x in phases), 3),
                      failed_phase_seconds=round(sum(x['seconds'] for x in attempts if x['exit_code'] != 0), 3),
                      all_observed_phase_seconds=round(sum(x['seconds'] for x in attempts), 3),
                      timing_source='Actual run_modules.py phase receipts; no estimated times')
    write('ATTEMPT_ACCOUNTING.json', accounting)

    dag_bytes = (P / 'src/declaration-dag.json').read_bytes()
    dag = json.loads(dag_bytes)
    nodes = {x['name']: x for x in dag['nodes']}
    assert len(nodes) == len(dag['nodes']) == dag['project_node_count']
    assert dag['roots'] == EXPECTED_ROOTS
    assert not [x for x in nodes.values() if x['kind'] == 'axiom']
    edges = set(nodes)
    for node in nodes.values():
        edges.update(node['type_edges'] + node['value_edges'])
    assert not [n for n in edges if any(k in n for k in FORBIDDEN_PROOF_TOKENS)]
    assert not [n for n in edges if has_forbidden_route(n)]
    assert not [n for n in dag['import_modules'] if has_forbidden_route(n)]
    assert nodes[ORDINARY_ROOT_DEF]['module'] == NAMES[0]

    axioms = {}
    logs = '\n'.join(x['log'] for x in phases if x['phase'] == 'strict')
    for name, values in re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", logs, re.S):
        values = sorted(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*', values))
        assert name not in axioms or axioms[name] == values
        axioms[name] = values
    for name in re.findall(r"'([^']+)' does not depend on any axioms", logs):
        assert name not in axioms or axioms[name] == []
        axioms[name] = []
    assert all(set(values) <= {'propext', 'Classical.choice', 'Quot.sound'} for values in axioms.values())
    assert all(name in axioms for name in EXPECTED_ROOTS)

    def closure(root):
        seen, todo = set(), [root]
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            if name in nodes:
                todo += nodes[name]['type_edges'] + nodes[name]['value_edges']
        return seen

    reachable = closure(FINITE_ROOT)
    assert all(name in reachable for name in REQUIRED_ACTUAL), [name for name in REQUIRED_ACTUAL if name not in reachable]
    gz = gzip.compress(dag_bytes, mtime=0)
    (P / 'declaration-dag.json.gz').write_bytes(gz)
    summary = dict(roots=dag['roots'], project_node_count=len(nodes), project_axioms=[],
                   actual_consumer=FINITE_ROOT, actual_consumer_project_nodes=len(set(nodes) & reachable),
                   required_actual_dependencies={name: True for name in REQUIRED_ACTUAL},
                   ordinary_root_definition=ORDINARY_ROOT_DEF, ordinary_root_definition_owner=nodes[ORDINARY_ROOT_DEF]['module'],
                   forbidden_reachable=[], forbidden_imports=[], forbidden_route_tokens=FORBIDDEN_ROUTE_TOKENS,
                   standard_axioms_only=True, local256_dependencies=False, old3_dependencies=False,
                   dag_gzip_bytes=len(gz), dag_gzip_sha256=sha(gz))
    write('DAG_SUMMARY.json', summary)
    write('AXIOMS.json', axioms)

    paths = (P / 'lean-path.txt').read_text().strip().split(':')
    assert Path(paths[0]).resolve() == P / 'lib'
    assert len(dag['import_modules']) == len(set(dag['import_modules']))
    new_by_name = {x['module']: x for x in new}
    imports = []
    for name in dag['import_modules']:
        if not (name.startswith('ImbalancedChen.') or name.startswith('Certificates.')):
            continue
        rel = Path(*name.split('.')).with_suffix('.olean')
        obj = next((Path(base) / rel for base in paths if (Path(base) / rel).is_file()), None)
        assert obj is not None, name
        data = obj.read_bytes()
        if name in all_borrowed_pins:
            pin_file(obj, all_borrowed_pins[name])
            status = 'prior_150_hash_verified' if name in prior_objects else 'additional_borrowed_hash_verified'
        else:
            assert name in NAMES[:3], 'Unexpected unpinned project import: ' + name
            assert sha(data) == new_by_name[name]['object_sha256'] and not obj.is_symlink()
            status = ROLES[name]
        imports.append(dict(module=name, path=str(obj), resolved=str(obj.resolve()),
                            bytes=len(data), sha256=sha(data), new_this_round=name in NAMES[:3], status=status))
    imported = {x['module'] for x in imports}
    assert imported == set(all_borrowed_pins) | set(NAMES[:3]), sorted(imported ^ (set(all_borrowed_pins) | set(NAMES[:3])))
    old = {x['module']: x for x in imports if not x['new_this_round']}
    identity = dict(count=len(imports), expected_project_import_count=154,
                    count_derived_from_actual_import_graph=True, prior_project_objects_verified=len(prior_objects),
                    prior_project_objects_in_actual_import_graph=len(imported & set(prior_objects)),
                    prior_project_objects_rebuilt=0, historical_dependency_objects_recompiled=0,
                    additional_borrowed_objects=1, additional_borrowed_modules=[ADDITIONAL_MODULE],
                    borrowed_imports_verified=len(old), newly_compiled_project_imports=3,
                    diagnostic_objects_outside_import_module_list=1, project_objects=imports,
                    ordered_lean_path=paths, compatibility_owner_in_import_graph=False)
    write('IMPORT_IDENTITY.json', identity)

    validation = dict(
        status='ORIGINAL_FINITE_POSITIVE_ENDPOINT_STRICT_KERNEL_DAG_ACCEPTED_CONDITIONAL_CERTIFICATE',
        date='2026-12-09', timezone='Asia/Shanghai', workroot=str(P), source_parent_commit=SOURCE_PARENT,
        adapted_from_finalizer_sha256=ADAPTED_FROM_SHA256, reused_cache_tool_sha256=CACHE_TOOL_SHA256,
        setup=setup, source_repair=repair, phases=[phase_summary(x) for x in phases],
        phase_seconds=accounting['accepted_phase_seconds'], attempt_accounting=accounting,
        new_objects=new, dag=summary, axioms=axioms, project_import_count=len(imports),
        prior_project_objects_verified=len(prior_objects), prior_project_objects_rebuilt=0,
        additional_borrowed_objects=1, borrowed_imports_verified=len(old),
        historical_dependency_objects_recompiled=0, new_ordinary_objects=4,
        definition_extraction_modules=1, existing_analytic_modules_reaccepted_with_new_imports=1,
        new_actual_finite_consumer_modules=1, diagnostic_modules=1,
        canonical_compatibility_source='ImbalancedChen/P4ACompactBaselineLimit.lean',
        canonical_compatibility_source_in_accepted_build=False,
        evidence_classes=['LEAN_CONDITIONAL_CERTIFICATE', 'LEAN_ACTUAL_FINITE_ANALYTIC_INTERFACE'],
        explicit_unpaid_premises=['hSource', 'hGeometry', 'hNumeric', 'hSum'],
        concrete_lean_rows_instantiated=False, existing_finite_certificate_premises=4, new_mathematical_assumptions=0,
        external_certificate_scope=11290, remainder_upper_q80='144428569432343675334761',
        mixed_upper_q80='144431295236735014372135', frozen_compact_upper='11960259849166/100000000000000',
        four_cost_exact_upper='5285728388805867881866768249097336653/776248380350956730465309201218404352',
        four_cost_readable_upper='680932614173843/100000000000000',
        actual_functional='P4ASameRhoCompact.originalOrdinaryRoot + actualExtendedThirdFiniteFunctional e m',
        finite_upper='(sum i, currentUpperEighteenPositive i) + originalDensityReserve / 4',
        common_buffer_and_mesh_thresholds_constructed=True, finite_approximation_is_caller_premise=False,
        tail_counted_once=True, density_reserve_fraction_used='1/4', coefficient_reserve_fraction_used='0',
        original_density_reserve='145007961227048312210593427530128000784681/11807308407697609823574244952794825721118720000',
        parent6_net_cost_connected=False, F037_physical_density_connected=False,
        old3_route='PAUSED_IMPORT_COST_SOURCE_ONLY', accepted_original_prefix=18, remaining_actual_integrals=11290,
        new_original_point_nodes=0, new_actual_original_leaves=0, F031='OPEN', F037='OPEN',
        new_frozen_F_closures=0, new_S1_root_closures=0, large_table_Lean_proof_deferred_by_user=True,
        active_resume_route='Original certificate U0 + exact ordinary-root identity + actual uniform finite approximation; four finite premises remain')
    write('VALIDATION.json', validation)

    old_config = json.loads((prior / 'cache-profile.json').read_text())
    roots, search = {'project': '.'}, ['project:lib']
    for i, path in enumerate(paths[1:], 1):
        roots['search' + str(i)] = path
        search.append('search' + str(i) + ':.')
    for key, value in old_config['roots'].items():
        if key.startswith('package'):
            roots[key] = value
    include = []
    for name in NAMES:
        rel = '/'.join(name.split('.'))
        include += ['project:src/' + rel + '.lean', 'project:lib/' + rel + '.olean']
    evidence = ['SETUP.json', 'PRIOR_IMPORT_BINDING.json', 'ADDITIONAL_BORROWED_IMPORT.json',
                'IMPORT_IDENTITY.json', 'NEW_OBJECT_IDENTITIES.json', 'DAG_SUMMARY.json', 'AXIOMS.json',
                'VALIDATION.json', 'FAILED_ATTEMPTS.json', 'ATTEMPT_ACCOUNTING.json',
                'SOURCE_REPAIR.json', 'declaration-dag.json.gz', 'metrics', 'tools',
                'run_modules.py', 'finalize_checkpoint.py', 'lean-path.txt']
    evidence += [x.name for x in sorted(P.glob('original-finite-endpoint-*_VALIDATION.json'))]
    for optional in ['attempts', 'MISSING_IMPORT_DIAGNOSIS.json', 'SELECTED_BUILD_SOURCES.json']:
        if (P / optional).exists():
            evidence.append(optional)
    config = dict(schema='lean-cache-config-v1', roots=roots, search_path=search,
                  source_roots=['project:src'], modules=[], include=include,
                  evidence=['project:' + name for name in evidence], dependency_roots=old_config['dependency_roots'])
    write('cache-profile.json', config)
    command = ['python3', str(P / 'tools/lean_cache.py'), 'backup', '--config', str(P / 'cache-profile.json'),
               '--project', str(P), '--lean', '/opt/lean/bin/lean', '--output', str(P / 'cache-bundle'), '--chunk-mib', '1']
    start = time.monotonic()
    result = subprocess.run(command, cwd=P, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    write('BACKUP_REPORT.json', dict(command=command, exit_code=result.returncode,
                                    seconds=time.monotonic() - start, log=result.stdout))
    assert result.returncode == 0, result.stdout
    manifest_bytes = (P / 'cache-bundle/manifest.json').read_bytes()
    manifest = json.loads(manifest_bytes)
    selected_objects = [x for x in manifest['entries'] if x['path'].endswith('.olean')]
    assert {x['path'] for x in selected_objects} == {
        'project/lib/' + name.replace('.', '/') + '.olean' for name in NAMES}
    archive = dict(kind='INCREMENTAL_SELECTED_OBJECT_DELTA', manifest_sha256=sha(manifest_bytes),
                   file_count=len(manifest['entries']), uncompressed_bytes=manifest['total_bytes'],
                   assets=[dict(name=f.name, bytes=f.stat().st_size, sha256=sha(f.read_bytes()))
                           for f in sorted((P / 'cache-bundle').iterdir()) if f.is_file()],
                   new_ordinary_objects=len(NAMES), prior_150_objects_embedded=False,
                   borrowed_verified_imports=len(old), additional_borrowed_objects=1,
                   standalone_complete_environment=False, compatibility_owner_object_included=False)
    write('ARCHIVE.json', archive)

    restore = Path(tempfile.mkdtemp(prefix='f031-original-finite-endpoint-restore-20261209.', dir='/workspace'))
    for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'cache-profile.json']:
        (restore / name).write_bytes((P / name).read_bytes())
    command = ['python3', str(P / 'tools/lean_cache.py'), 'restore', '--project', str(restore),
               '--config', str(restore / 'cache-profile.json'), '--lean', '/opt/lean/bin/lean',
               '--bundle', str(P / 'cache-bundle'), '--manifest-sha256', sha(manifest_bytes)]
    start = time.monotonic()
    result = subprocess.run(command, cwd=restore, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    checkpoint = dict(status='RESTORE_IN_PROGRESS', restore_directory=str(restore), restore_command=command,
                      restore_exit_code=result.returncode, restore_log=result.stdout,
                      restore_command_seconds=time.monotonic() - start, archive=archive,
                      independent_kernel_recheck=False, prior_project_objects_rebuilt=0)
    if result.returncode != 0:
        checkpoint['status'] = 'RESTORE_FAILED'
        write('CHECKPOINT.json', checkpoint)
        raise AssertionError(result.stdout)
    for name, item in old.items():
        source = Path(item['resolved'])
        pin_file(source, item)
        target = (restore / 'lib' / Path(*name.split('.'))).with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        assert not target.exists() and not target.is_symlink(), str(target)
        target.symlink_to(source)
    for item in new:
        rel = Path(*item['module'].split('.'))
        source = (restore / 'src' / rel).with_suffix('.lean')
        obj = (restore / 'lib' / rel).with_suffix('.olean')
        assert not source.is_symlink() and not obj.is_symlink()
        assert sha(source.read_bytes()) == item['source_sha256']
        assert sha(obj.read_bytes()) == item['object_sha256']
    env = os.environ.copy()
    env['LEAN_PATH'] = ':'.join([str(restore / 'lib')] + paths[1:])
    probe = ('import OriginalCertificateFiniteEndpointAudit\n#check ' + FINITE_ROOT +
             '\n#check ' + ROOT_IDEAL + '\n#print axioms ' + FINITE_ROOT + '\n')
    import_command = ['/opt/lean/bin/lean', '-j1', '-M8192', '-DwarningAsError=true', '--stdin']
    import_start = time.monotonic()
    imported = subprocess.run(import_command, input=probe, cwd=restore, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    checkpoint.update(import_command=import_command, import_probe=probe,
                      import_exit_code=imported.returncode, import_log=imported.stdout,
                      import_seconds=time.monotonic() - import_start,
                      seconds=round(time.monotonic() - start, 3),
                      new_object_hashes_verified=len(new), borrowed_import_hashes_verified=len(old),
                      prior_150_hashes_verified=len(prior_objects), additional_borrowed_hashes_verified=1,
                      historical_dependency_objects_recompiled=0)
    checkpoint['status'] = ('ARCHIVE_RESTORED_AND_ACTUAL_FINITE_ROOT_IMPORT_VERIFIED'
                            if imported.returncode == 0 else 'RESTORED_ROOT_IMPORT_FAILED')
    write('CHECKPOINT.json', checkpoint)
    assert imported.returncode == 0, imported.stdout
    print(json.dumps(dict(status=validation['status'], DAG_nodes=len(nodes),
                          actual_project_imports=len(imports), prior_pins=len(prior_objects),
                          additional_borrowed=1, new_objects=len(new),
                          accepted_phase_seconds=accounting['accepted_phase_seconds'],
                          failed_phase_seconds=accounting['failed_phase_seconds'],
                          manifest_sha256=sha(manifest_bytes), restore=str(restore))), flush=True)


if __name__ == '__main__':
    main()
