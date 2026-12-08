"""Build and restore the row13 delta; unchanged imports and package tools stay borrowed.

Usage: python3 backup_restore.py WORKROOT PRIOR_MANIFEST_SHA256
Evidence destination: F031Prefix14D10ReuseAcceptance20261208.
"""
import pathlib, json, hashlib, tempfile, subprocess, time, os, sys

assert len(sys.argv) == 3, 'backup_restore.py WORKROOT PRIOR_MANIFEST_SHA256'
p = pathlib.Path(sys.argv[1]).resolve()
prior_manifest_sha = sys.argv[2]
assert len(prior_manifest_sha) == 64 and all(c in '0123456789abcdef' for c in prior_manifest_sha)
setup = json.loads((p / 'SETUP.json').read_text())
assert str(p) == setup['workroot']
assert setup['source_parent_commit'] == 'fde7400212b22e5c953651682fb343b9c066da7e'
assert setup['old_objects_rebuilt'] == 0 and not setup['prior_object_pin_mismatches']
prior = pathlib.Path(setup['prior_workroot'])
old_config = json.loads((prior / 'cache-profile.json').read_text())
prior_manifest_raw = (prior / 'cache-bundle/manifest.json').read_bytes()
assert hashlib.sha256(prior_manifest_raw).hexdigest() == setup['prior_manifest_sha256'] == prior_manifest_sha
MODULES = ['ImbalancedChen.P2OriginalCompactPrimitive2DRow13D10',
           'ImbalancedChen.P4AOriginalCompactPrefix14Split', 'Prefix14Acceptance']
validation = json.loads((p / 'VALIDATION.json').read_text())
assert validation['status'] == 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW13_D10_REUSE_AND_PREFIX14_CONSUMERS'
assert validation['workroot'] == str(p)
assert validation['numeric_geometry_acceptance_task_id'] != 'PENDING_ACTUAL_TASK_ID'
assert validation['scope']['new_trial2_row_ids'] == [13]
assert validation['scope']['remaining_dfs_integrals'] == 11294
assert validation['scope']['next_source_row_id'] == 53
successful_raw = sorted({x['raw_log_file'] for x in validation['phases']})
assert successful_raw
rejected = validation['rejected_attempts']
failed_raw = [item['file'] for item in rejected]
assert len(set(failed_raw)) == len(failed_raw)
assert not set(successful_raw) & set(failed_raw)
for name in successful_raw + failed_raw:
    assert not pathlib.Path(name).is_absolute() and '..' not in pathlib.Path(name).parts, name
expected = json.loads((p / 'NEW_OBJECT_IDENTITIES.json').read_text())
assert len(expected) == 3 and {x['module'] for x in expected} == set(MODULES)
by_module = {x['module']: x for x in expected}
assert validation['new_objects'] == expected
accepted_by_phase = {(x['module'], x['phase']): x for x in validation['phases']}
assert len(accepted_by_phase) == len(validation['phases']) == 2 * len(expected)
assert set(accepted_by_phase) == {(module, phase) for module in MODULES for phase in ['strict', 'kernel']}
phases = []
for name in successful_raw:
    for phase in json.loads((p / name).read_text())['phases']:
        assert phase['exit_code'] == 0, (name, phase)
        item = by_module[phase['module']]
        assert phase['source_sha256'] == item['source_sha256'], name
        assert phase['object_sha256'] == item['object_sha256'], name
        summary = accepted_by_phase[(phase['module'], phase['phase'])]
        assert summary['raw_log_file'] == name
        for key in ['exit_code', 'source_sha256', 'object_sha256', 'object_bytes', 'command', 'cwd', 'seconds']:
            assert summary[key] == phase[key], (name, key)
        assert hashlib.sha256(phase['log'].encode()).hexdigest() == summary['log_sha256'], name
        phases.append(phase)
assert len(phases) == 2 * len(expected)
assert {(x['module'], x['phase']) for x in phases} == {
    (module, phase) for module in MODULES for phase in ['strict', 'kernel']}
rejected_source_checks = []
for item in rejected:
    name = item['file']
    raw = (p / name).read_bytes()
    assert len(raw) == item['bytes'] and hashlib.sha256(raw).hexdigest() == item['sha256'], name
    assert item['accepted'] is False and item['accepted_coverage_delta'] == 0, name
    records = json.loads(raw)['phases']
    failed = [x for x in records if x['module'] == item['module'] and
              x['phase'] == item['phase'] and x['exit_code'] == item['exit_code']]
    assert len(failed) == 1 and failed[0]['exit_code'] != 0, name
    phase = failed[0]
    assert phase['source_sha256'] == item['source_sha256'], name
    assert phase['object_bytes'] == item['object_bytes'], name
    if phase['object_bytes'] == 0:
        assert phase['object_sha256'] is None, name
    source_name = item['source_snapshot']
    parts = pathlib.Path(source_name).parts
    assert not pathlib.Path(source_name).is_absolute() and parts[0] == 'attempts' and '..' not in parts
    snapshot = p / source_name
    assert snapshot.is_file() and not snapshot.is_symlink()
    source_raw = snapshot.read_bytes()
    assert hashlib.sha256(source_raw).hexdigest() == item['source_sha256'], source_name
    raw_copy = snapshot.parent / pathlib.Path(name).name
    assert raw_copy.read_bytes() == raw, str(raw_copy)
    rejected_source_checks.append({'raw_file': name, 'raw_sha256': item['sha256'],
                                   'source_snapshot': source_name, 'source_bytes': len(source_raw),
                                   'source_sha256': item['source_sha256'], 'task_id': item['task_id']})
old = json.loads((p / 'PRIOR_IMPORT_BINDING.json').read_text())['objects']
imports = json.loads((p / 'IMPORT_IDENTITY.json').read_text())['project_objects']
assert len(old) == len({x['module'] for x in old}) == setup['prior_object_pins_matched'] == 86
assert len(imports) == len({x['module'] for x in imports}) == len(old) + len(MODULES[:2])
assert {x['module'] for x in imports} == {x['module'] for x in old} | set(MODULES[:2])
assert validation['imports']['count'] == len(imports)
assert validation['imports']['prior_round_pins_matched'] == len(old)
assert not validation['imports']['prior_round_pin_mismatches']
tooling_record = json.loads((p / 'EXISTING_PRIVATE_TOOLING.json').read_text())
assert tooling_record == validation['existing_private_name_tooling']
assert tooling_record['module'] == 'Batteries.Tactic.OpenPrivate'
assert tooling_record['existing_tooling_rebuilt'] is False
assert tooling_record['local_scoped_names_only'] is True
assert tooling_record['new_exported_private_aliases'] == 0
tooling = tooling_record['files']
assert len(tooling) == len({x['path'] for x in tooling}) == 7
for item in tooling:
    f = pathlib.Path(item['path'])
    assert f.stat().st_size == item['bytes']
    assert hashlib.sha256(f.read_bytes()).hexdigest() == item['sha256'], str(f)
# Preserve only this round's actual setup transport record, when present.
transport_names = []
transport = validation.get('setup_transport')
if (p / 'SETUP_TRANSPORT.json').exists() or transport is not None:
    assert isinstance(transport, dict)
    assert json.loads((p / 'SETUP_TRANSPORT.json').read_text()) == transport
    assert transport['workroot'] == str(p)
    if transport['initial_task_exit_code'] != 0:
        assert transport['repair_task_exit_code'] == 0
    assert transport['proof_scope_changed'] is False
    transport_names.append('SETUP_TRANSPORT.json')

control_names = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']
prior_entries = {x['path']: x for x in json.loads(prior_manifest_raw)['entries']}
assert setup['cache_tool_commit'] == 'aa43d92eeedb77234f4ab1a4be7aad9dab27341e'
for name, expected_sha in {
    'tools/lean_cache.py': '2b13fe9afbd64a12799e0a1dac8b7e501efdd95e0cea20bd72a5d0f719ac6cd5',
    'tools/lean_cache_imports.lean': '881ac1704a72e7ed24d3b433e4f7844f4863aebac1f2cd87b7809c63e443a087',
}.items():
    assert hashlib.sha256((p / name).read_bytes()).hexdigest() == expected_sha == prior_entries['project/' + name]['sha256']
controls = []
for name in control_names:
    data = (prior / name).read_bytes()
    h = hashlib.sha256(data).hexdigest()
    assert h == prior_entries['project/' + name]['sha256']
    (p / name).write_bytes(data)
    controls.append({'name': name, 'bytes': len(data), 'sha256': h})
(p / 'CONTROL_IDENTITY.json').write_text(json.dumps({'prior_manifest_sha256': hashlib.sha256(prior_manifest_raw).hexdigest(),
                                                    'controls': controls}, indent=2) + '\n')
paths = (p / 'lean-path.txt').read_text().strip().split(':')
assert paths[0] == str(p / 'lib')
roots = {'project': '.'}
search = ['project:lib']
for i, path in enumerate(paths[1:], 1):
    roots['search' + str(i)] = path
    search.append('search' + str(i) + ':.')
for key, value in old_config['roots'].items():
    if key.startswith('package'):
        roots[key] = value
include = []
for module in MODULES:
    rel = '/'.join(module.split('.'))
    src, obj = p / ('src/' + rel + '.lean'), p / ('lib/' + rel + '.olean')
    assert src.is_file() and not src.is_symlink() and obj.is_file() and not obj.is_symlink(), module
    assert src.stat().st_size == by_module[module]['source_bytes'], module
    assert obj.stat().st_size == by_module[module]['object_bytes'], module
    assert hashlib.sha256(src.read_bytes()).hexdigest() == by_module[module]['source_sha256'], module
    assert hashlib.sha256(obj.read_bytes()).hexdigest() == by_module[module]['object_sha256'], module
    include += ['project:src/' + rel + '.lean', 'project:lib/' + rel + '.olean']
evidence = ['SETUP.json', 'PRIOR_IMPORT_BINDING.json', 'IMPORT_IDENTITY.json',
            'NEW_OBJECT_IDENTITIES.json', 'AXIOMS.json', 'DAG_SUMMARY.json',
            'declaration-dag.json.gz', 'VALIDATION.json', 'PRECHECK.md',
            'ROW13_REUSE_SCREEN.json', 'ROW13_SOURCE_IDENTITY.json',
            'ROW13_GEOMETRY_PRECHECK.json', 'ROW13_GEOMETRY_SOURCE_IDENTITY.json', 'COST_FRONTIER.md',
            'EXISTING_PRIVATE_TOOLING.json',
            'SCOPE_AUDIT.json', 'SCOPE_VALIDATION_BINDING.json',
            'setup_at_run.py', 'postprocess_at_run.py', 'run_modules.py',
            'backup_restore.py', 'export.py', 'bind_scope.py',
            'CONTROL_IDENTITY.json', 'metrics', 'tools']
evidence += successful_raw + failed_raw + transport_names
if (p / 'SUPPLIER_OWNER_CORRECTION.json').is_file():
    evidence.append('SUPPLIER_OWNER_CORRECTION.json')
if rejected:
    evidence.append('attempts')
if (p / 'prechecks').exists():
    assert (p / 'prechecks').is_dir()
    evidence.append('prechecks')
for name in evidence:
    assert (p / name).exists(), name
config = {'schema': 'lean-cache-config-v1', 'roots': roots, 'search_path': search,
          'source_roots': ['project:src'], 'modules': [], 'include': include,
          'evidence': ['project:' + x for x in evidence],
          'dependency_roots': old_config['dependency_roots']}
(p / 'cache-profile.json').write_text(json.dumps(config, indent=2) + '\n')
cmd = ['python3', str(p / 'tools/lean_cache.py'), 'backup', '--config', str(p / 'cache-profile.json'),
       '--project', str(p), '--lean', '/opt/lean/bin/lean', '--output', str(p / 'cache-bundle'), '--chunk-mib', '1']
start = time.monotonic()
r = subprocess.run(cmd, cwd=p, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
backup = {'command': cmd, 'cwd': str(p), 'exit_code': r.returncode,
          'seconds': round(time.monotonic() - start, 3), 'log': r.stdout}
(p / 'BACKUP_REPORT.json').write_text(json.dumps(backup, indent=2) + '\n')
assert r.returncode == 0, r.stdout
bundle = p / 'cache-bundle'
manifest_raw = (bundle / 'manifest.json').read_bytes()
manifest = json.loads(manifest_raw)
manifest_sha = hashlib.sha256(manifest_raw).hexdigest()
assets = [{'name': f.name, 'bytes': f.stat().st_size, 'sha256': hashlib.sha256(f.read_bytes()).hexdigest()}
          for f in sorted(bundle.iterdir()) if f.is_file()]
archive = {'evidence_directory': 'F031Prefix14D10ReuseAcceptance20261208',
           'cache_tool_commit': setup['cache_tool_commit'], 'manifest_sha256': manifest_sha,
           'file_count': len(manifest['entries']), 'uncompressed_bytes': manifest['total_bytes'],
           'assets': assets, 'asset_bytes': sum(x['bytes'] for x in assets),
           'new_actual_objects': len(expected), 'shared_imports_borrowed': len(old),
           'actual_project_imports_verified': len(imports),
           'existing_private_name_tooling_files_borrowed': len(tooling),
           'rejected_attempt_sources_verified': rejected_source_checks,
           'standalone_complete_environment': False, 'github_release_uploaded': False}
(p / 'ARCHIVE.json').write_text(json.dumps(archive, indent=2) + '\n')
print(json.dumps({'phase': 'backup', 'seconds': backup['seconds'], 'archive': archive}), flush=True)

q = pathlib.Path(tempfile.mkdtemp(prefix='f031-prefix14-restore-20261208.', dir='/workspace'))
(q / 'cache-profile.json').write_bytes((p / 'cache-profile.json').read_bytes())
# Restore validates the project context first: all three controls must already exist.
for item in controls:
    name = item['name']
    data = (p / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == item['sha256']
    (q / name).write_bytes(data)
    assert hashlib.sha256((q / name).read_bytes()).hexdigest() == item['sha256']
phases = []
def run(phase, command, cwd, env=None, stdin=None):
    started = time.monotonic()
    result = subprocess.run(command, cwd=cwd, env=env, input=stdin,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    entry = {'phase': phase, 'command': command, 'cwd': str(cwd), 'exit_code': result.returncode,
             'seconds': round(time.monotonic() - started, 3), 'log': result.stdout}
    if stdin is not None:
        entry['stdin'] = stdin
    phases.append(entry)
    (p / 'RESTORE_RAW.json').write_text(json.dumps({'restore_directory': str(q), 'phases': phases}, indent=2) + '\n')
    print(json.dumps({k: entry[k] for k in ['phase', 'exit_code', 'seconds']}), flush=True)
    assert result.returncode == 0, result.stdout
    return result

run('restore', ['python3', str(p / 'tools/lean_cache.py'), 'restore', '--project', str(q),
                '--config', str(q / 'cache-profile.json'), '--lean', '/opt/lean/bin/lean',
                '--bundle', str(bundle), '--manifest-sha256', manifest_sha], q)
for item in old:
    f = pathlib.Path(item['resolved'])
    assert f.stat().st_size == item['bytes'], item['module']
    assert hashlib.sha256(f.read_bytes()).hexdigest() == item['sha256'], item['module']
    target = (q / 'lib' / pathlib.Path(*item['module'].split('.'))).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    assert not target.exists() and not target.is_symlink(), str(target)
    target.symlink_to(f)
new = []
for item in expected:
    rel = pathlib.Path(*item['module'].split('.'))
    src, f = (q / 'src' / rel).with_suffix('.lean'), (q / 'lib' / rel).with_suffix('.olean')
    assert src.is_file() and not src.is_symlink() and f.is_file() and not f.is_symlink()
    assert src.stat().st_size == item['source_bytes']
    assert hashlib.sha256(src.read_bytes()).hexdigest() == item['source_sha256']
    assert f.stat().st_size == item['object_bytes']
    h = hashlib.sha256(f.read_bytes()).hexdigest()
    assert h == item['object_sha256']
    new.append({'module': item['module'], 'path': str(f), 'sha256': h,
                'bytes': f.stat().st_size, 'ordinary_file': True,
                'source_sha256': item['source_sha256'], 'source_bytes': item['source_bytes']})
for item in imports:
    f = (q / 'lib' / pathlib.Path(*item['module'].split('.'))).with_suffix('.olean')
    assert f.stat().st_size == item['bytes'], item['module']
    assert hashlib.sha256(f.read_bytes()).hexdigest() == item['sha256'], item['module']
# These unchanged package files remain borrowed from the pinned environment.
assert json.loads((q / 'EXISTING_PRIVATE_TOOLING.json').read_text()) == tooling_record
tooling_rechecked = []
for item in tooling:
    f = pathlib.Path(item['path'])
    assert f.stat().st_size == item['bytes']
    assert hashlib.sha256(f.read_bytes()).hexdigest() == item['sha256'], str(f)
    tooling_rechecked.append({'path': str(f), 'bytes': f.stat().st_size, 'sha256': item['sha256']})
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(q / 'lib')] + paths[1:])
run('restored_actual_import', ['/opt/lean/bin/lean', '-j1', '-M8192', '--stdin'], q, env,
    'import Prefix14Acceptance\n#check ImbalancedChen.P4AOriginalCompactPrefix14Split.originalCompactThird_le_prefix14_add_fixed_dfs_drop14\n')
for module in MODULES:
    run('restored_kernel_' + module, ['/opt/lean/bin/leanchecker', '-v', module], q / 'lib', env)
checkpoint = {'status': 'DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS',
              'restore_directory': str(q), 'archive': archive, 'phases': phases,
              'restored_new_objects': new, 'actual_import_object_hashes_matched': len(imports),
              'shared_imports_borrowed': len(old), 'standalone_complete_environment': False,
              'existing_private_name_tooling_files_rechecked': len(tooling_rechecked),
              'existing_private_name_tooling_identities_rechecked': tooling_rechecked,
              'rejected_attempt_sources_verified': rejected_source_checks,
              'old_objects_rebuilt': 0, 'github_release_uploaded': False}
(p / 'CHECKPOINT.json').write_text(json.dumps(checkpoint, indent=2) + '\n')
print(json.dumps({'checkpoint_status': checkpoint['status'], 'restore_directory': str(q),
                  'imports_matched': len(imports), 'restored_new_objects': len(new)}), flush=True)
