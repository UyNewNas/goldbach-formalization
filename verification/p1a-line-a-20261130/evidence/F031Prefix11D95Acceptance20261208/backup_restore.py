import pathlib, json, hashlib, tempfile, subprocess, time, os

p = pathlib.Path(__file__).resolve().parent
setup = json.loads((p / 'SETUP.json').read_text())
assert str(p) == setup['workroot'] == '/workspace/f031-row10-d95-20261208.hkm3vw_0'
prior = pathlib.Path(setup['prior_workroot'])
assert str(prior) == '/workspace/f031-row6-d95-20261208.btjh5dip'
old_config = json.loads((prior / 'cache-profile.json').read_text())
prior_manifest_raw = (prior / 'cache-bundle/manifest.json').read_bytes()
assert hashlib.sha256(prior_manifest_raw).hexdigest() == 'fde30d123cd68086160e4e4ee25b176f14bf002eeebaaa4d3cb8c9cf9ef0dc01'
modules = ['ImbalancedChen.P2OriginalCompactPrimitive2DRow10D95',
           'ImbalancedChen.P4AOriginalCompactPrefix11Split', 'Prefix11Acceptance']
validation = json.loads((p / 'VALIDATION.json').read_text())
successful_raw = ['ROW10_PREFIX11_ACCEPTANCE_1_VALIDATION.json']
rejected = validation.get('rejected_attempts', [])
failed_raw = [item['file'] for item in rejected]
assert len(set(failed_raw)) == len(failed_raw)
assert not set(successful_raw) & set(failed_raw)
expected = json.loads((p / 'NEW_OBJECT_IDENTITIES.json').read_text())
assert len(expected) == 3 and {x['module'] for x in expected} == set(modules)
by_module = {x['module']: x for x in expected}
assert validation['new_objects'] == expected
phases = []
for name in successful_raw:
    for phase in json.loads((p / name).read_text())['phases']:
        assert phase['exit_code'] == 0, (name, phase)
        item = by_module[phase['module']]
        assert phase['source_sha256'] == item['source_sha256'], name
        assert phase['object_sha256'] == item['object_sha256'], name
        phases.append(phase)
assert len(phases) == 6
assert {(x['module'], x['phase']) for x in phases} == {
    (module, phase) for module in modules for phase in ['strict', 'kernel']}
for item in rejected:
    name = item['file']
    assert not pathlib.Path(name).is_absolute() and '..' not in pathlib.Path(name).parts, name
    raw = (p / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == item['sha256'], name
    assert item['accepted'] is False, name
    failed = [x for x in json.loads(raw)['phases'] if x['exit_code'] != 0]
    assert failed, name
    if item.get('source_sha256') is not None:
        assert item['source_sha256'] in {x['source_sha256'] for x in failed}, name
    if item.get('object_bytes') == 0:
        assert all(x['object_bytes'] == 0 and x['object_sha256'] is None for x in failed), name
old = json.loads((p / 'PRIOR_IMPORT_BINDING.json').read_text())['objects']
imports = json.loads((p / 'IMPORT_IDENTITY.json').read_text())['project_objects']
assert len(old) == 80 and len({x['module'] for x in old}) == 80
assert len(imports) == 82 and len({x['module'] for x in imports}) == 82
assert {x['module'] for x in imports} == {x['module'] for x in old} | set(modules[:2])

control_names = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']
prior_entries = {x['path']: x for x in json.loads(prior_manifest_raw)['entries']}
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
for module in modules:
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
            'ROW10_REUSE_SCREEN.json', 'ROW10_SOURCE_IDENTITY.json',
            'ROW10_GEOMETRY_SOURCE_IDENTITY.json', 'COST_FRONTIER.md',
            'SUPPLIER_SOURCE_READ.json', 'SCOPE_AUDIT.json', 'SCOPE_VALIDATION_BINDING.json',
            'setup_at_run.py', 'postprocess_at_run.py', 'run_modules.py',
            'backup_restore.py', 'export.py', 'bind_scope.py',
            'CONTROL_IDENTITY.json', 'metrics', 'tools']
evidence += successful_raw + failed_raw
if (p / 'attempts').exists():
    assert (p / 'attempts').is_dir()
    evidence.append('attempts')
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
archive = {'cache_tool_commit': setup['cache_tool_commit'], 'manifest_sha256': manifest_sha,
           'file_count': len(manifest['entries']), 'uncompressed_bytes': manifest['total_bytes'],
           'assets': assets, 'asset_bytes': sum(x['bytes'] for x in assets),
           'new_actual_objects': 3, 'shared_imports_borrowed': 80,
           'standalone_complete_environment': False, 'github_release_uploaded': False}
(p / 'ARCHIVE.json').write_text(json.dumps(archive, indent=2) + '\n')
print(json.dumps({'phase': 'backup', 'seconds': backup['seconds'], 'archive': archive}), flush=True)

q = pathlib.Path(tempfile.mkdtemp(prefix='f031-prefix11-restore-20261208.', dir='/workspace'))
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
# No new private-name tooling is introduced by this round's ordinary Row6 import.
tooling = validation.get('existing_private_name_tooling', {}).get('files', [])
for item in tooling:
    f = pathlib.Path(item['path'])
    assert f.stat().st_size == item['bytes']
    assert hashlib.sha256(f.read_bytes()).hexdigest() == item['sha256'], str(f)
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(q / 'lib')] + paths[1:])
run('restored_actual_import', ['/opt/lean/bin/lean', '-j1', '-M8192', '--stdin'], q, env,
    'import Prefix11Acceptance\n#check ImbalancedChen.P4AOriginalCompactPrefix11Split.originalCompactThird_le_prefix11_add_fixed_dfs_drop11\n')
for module in modules:
    run('restored_kernel_' + module, ['/opt/lean/bin/leanchecker', '-v', module], q / 'lib', env)
checkpoint = {'status': 'DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS',
              'restore_directory': str(q), 'archive': archive, 'phases': phases,
              'restored_new_objects': new, 'actual_import_object_hashes_matched': len(imports),
              'shared_imports_borrowed': len(old), 'standalone_complete_environment': False,
              'existing_private_name_tooling_files_rechecked': len(tooling),
              'old_objects_rebuilt': 0, 'github_release_uploaded': False}
(p / 'CHECKPOINT.json').write_text(json.dumps(checkpoint, indent=2) + '\n')
print(json.dumps({'checkpoint_status': checkpoint['status'], 'restore_directory': str(q),
                  'imports_matched': len(imports), 'restored_new_objects': len(new)}), flush=True)
