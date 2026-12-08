import pathlib, json, hashlib, tempfile, subprocess, time, os

p = pathlib.Path(__file__).resolve().parent
setup = json.loads((p / 'SETUP.json').read_text())
prior = pathlib.Path(setup['prior_workroot'])
old_config = json.loads((prior / 'cache-profile.json').read_text())
prior_manifest_raw = (prior / 'cache-bundle/manifest.json').read_bytes()
assert hashlib.sha256(prior_manifest_raw).hexdigest() == 'dcca8dab0ccb82549a29e7deb405a75c6e2ccc295bbf3cf72374dc03c2701a6e'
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
roots = {'project': '.'}
search = ['project:lib']
for i, path in enumerate(paths[1:], 1):
    roots['search' + str(i)] = path
    search.append('search' + str(i) + ':.')
for key, value in old_config['roots'].items():
    if key.startswith('package'):
        roots[key] = value
modules = ['ImbalancedChen.P2OriginalCompactPrimitive2DNext3D10',
           'ImbalancedChen.P4AOriginalCompactPrefix9Split', 'Prefix9Acceptance']
include = []
for module in modules:
    rel = '/'.join(module.split('.'))
    include += ['project:src/' + rel + '.lean', 'project:lib/' + rel + '.olean']
evidence = ['SETUP.json', 'PRIOR_IMPORT_BINDING.json', 'NEXT3_NUMERIC_1_VALIDATION.json',
            'PREFIX9_GEOMETRY_ACCEPTANCE_1_VALIDATION.json', 'IMPORT_IDENTITY.json',
            'NEW_OBJECT_IDENTITIES.json', 'AXIOMS.json', 'DAG_SUMMARY.json',
            'declaration-dag.json.gz', 'VALIDATION.json', 'PRECHECK.md', 'NUMERICAL_SCREEN.json',
            'NEXT3_SOURCE_IDENTITY.json', 'NEXT3_GEOMETRY_SOURCE_IDENTITY.json', 'SCOPE_AUDIT.json',
            'FOUR_COST_RECOVERY.md', 'postprocess_at_run.py', 'run_modules.py', 'backup_restore.py',
            'CONTROL_IDENTITY.json', 'BACKUP_ATTEMPT1.json', 'metrics', 'tools']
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
           'new_actual_objects': 3, 'shared_imports_borrowed': 76,
           'standalone_complete_environment': False, 'github_release_uploaded': False}
(p / 'ARCHIVE.json').write_text(json.dumps(archive, indent=2) + '\n')
print(json.dumps({'phase': 'backup', 'seconds': backup['seconds'], 'archive': archive}), flush=True)

q = pathlib.Path(tempfile.mkdtemp(prefix='f031-prefix9-restore-20261208.', dir='/workspace'))
(q / 'cache-profile.json').write_bytes((p / 'cache-profile.json').read_bytes())
for name in control_names:
    (q / name).write_bytes((p / name).read_bytes())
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
old = json.loads((p / 'PRIOR_IMPORT_BINDING.json').read_text())['objects']
for item in old:
    f = pathlib.Path(item['resolved'])
    assert hashlib.sha256(f.read_bytes()).hexdigest() == item['sha256'], item['module']
    target = (q / 'lib' / pathlib.Path(*item['module'].split('.'))).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    assert not target.exists() and not target.is_symlink(), str(target)
    target.symlink_to(f)
expected = json.loads((p / 'NEW_OBJECT_IDENTITIES.json').read_text())
new = []
for item in expected:
    f = (q / 'lib' / pathlib.Path(*item['module'].split('.'))).with_suffix('.olean')
    assert f.is_file() and not f.is_symlink()
    h = hashlib.sha256(f.read_bytes()).hexdigest()
    assert h == item['object_sha256']
    new.append({'module': item['module'], 'path': str(f), 'sha256': h,
                'bytes': f.stat().st_size, 'ordinary_file': True})
imports = json.loads((p / 'IMPORT_IDENTITY.json').read_text())['project_objects']
for item in imports:
    f = (q / 'lib' / pathlib.Path(*item['module'].split('.'))).with_suffix('.olean')
    assert hashlib.sha256(f.read_bytes()).hexdigest() == item['sha256'], item['module']
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(q / 'lib')] + paths[1:])
run('restored_actual_import', ['/opt/lean/bin/lean', '-j1', '-M8192', '--stdin'], q, env,
    'import Prefix9Acceptance\n#check ImbalancedChen.P4AOriginalCompactPrefix9Split.originalCompactThird_le_prefix9_add_fixed_dfs_drop9\n')
for module in modules:
    run('restored_kernel_' + module, ['/opt/lean/bin/leanchecker', '-v', module], q / 'lib', env)
checkpoint = {'status': 'DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS',
              'restore_directory': str(q), 'archive': archive, 'phases': phases,
              'restored_new_objects': new, 'actual_import_object_hashes_matched': len(imports),
              'shared_imports_borrowed': len(old), 'standalone_complete_environment': False,
              'old_objects_rebuilt': 0, 'github_release_uploaded': False}
(p / 'CHECKPOINT.json').write_text(json.dumps(checkpoint, indent=2) + '\n')
print(json.dumps({'checkpoint_status': checkpoint['status'], 'restore_directory': str(q),
                  'imports_matched': len(imports), 'restored_new_objects': len(new)}), flush=True)
