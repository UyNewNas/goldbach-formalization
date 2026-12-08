import pathlib, json, hashlib, tarfile, io

p = pathlib.Path(__file__).resolve().parent
checkpoint = json.loads((p / 'CHECKPOINT.json').read_text())
assert checkpoint['status'] == 'DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS'
assert all(x['exit_code'] == 0 for x in checkpoint['phases'])
assert checkpoint['shared_imports_borrowed'] == 78
assert checkpoint['actual_import_object_hashes_matched'] == 80
assert len(checkpoint['restored_new_objects']) == 3
assert not checkpoint['standalone_complete_environment']
modules = ['ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95',
           'ImbalancedChen.P4AOriginalCompactPrefix10Split', 'Prefix10Acceptance']
expected = json.loads((p / 'NEW_OBJECT_IDENTITIES.json').read_text())
assert len(expected) == 3 and {x['module'] for x in expected} == set(modules)
by_module = {x['module']: x for x in expected}
successful_raw = ['ROW6_NUMERIC_3_VALIDATION.json',
                  'PREFIX10_GEOMETRY_ACCEPTANCE_2_VALIDATION.json']
failed_raw = ['ROW6_NUMERIC_1_VALIDATION.json', 'ROW6_NUMERIC_2_VALIDATION.json',
              'PREFIX10_GEOMETRY_ACCEPTANCE_1_VALIDATION.json']
names = ['VALIDATION.json', 'IMPORT_IDENTITY.json', 'NEW_OBJECT_IDENTITIES.json', 'AXIOMS.json',
         'DAG_SUMMARY.json', 'PRIOR_IMPORT_BINDING.json', 'SETUP.json', 'SCOPE_AUDIT.json',
         'SCOPE_VALIDATION_BINDING.json', 'PRECHECK.md', 'ROW6_REUSE_SCREEN.json',
         'ROW6_SOURCE_IDENTITY.json', 'ROW6_GEOMETRY_SOURCE_IDENTITY.json', 'COST_FRONTIER.md',
         'PRIVATE_IMPORT_PROBE.json', 'OPEN_PRIVATE_TOOLING.json', 'SOURCE_READ.json',
         'ARCHIVE.json', 'BACKUP_REPORT.json', 'CONTROL_IDENTITY.json', 'CHECKPOINT.json',
         'RESTORE_RAW.json', 'cache-profile.json', 'declaration-dag.json.gz',
         'postprocess_at_run.py', 'run_modules.py', 'backup_restore.py', 'export.py']
names += successful_raw + failed_raw
mapping = {name: p / name for name in names}
for name in successful_raw:
    records = json.loads((p / name).read_text())['phases']
    assert records and all(x['exit_code'] == 0 for x in records), name
for name in failed_raw:
    records = json.loads((p / name).read_text())['phases']
    assert records and any(x['exit_code'] != 0 for x in records), name
for module in modules:
    f = (p / 'src' / pathlib.Path(*module.split('.'))).with_suffix('.lean')
    assert hashlib.sha256(f.read_bytes()).hexdigest() == by_module[module]['source_sha256']
    mapping[f.name] = f
# Export every local evidence document and script; the output index cannot index itself.
for pattern in ['*.json', '*.md', '*.py']:
    for f in sorted(p.glob(pattern)):
        if f.name != 'EXPORT_INDEX.json':
            mapping[f.name] = f
for name in ['attempts/ROW6_NUMERIC_1.lean', 'attempts/ROW6_NUMERIC_2.lean',
             'attempts/PREFIX10_GEOMETRY_1.lean', 'attempts/SCOPE_AUDIT_PRE_GEOMETRY_FIX.json']:
    assert (p / name).is_file(), name
for directory in ['attempts', 'metrics', 'tools']:
    assert (p / directory).is_dir(), directory
    for f in sorted((p / directory).rglob('*')):
        if f.is_file():
            mapping[f.relative_to(p).as_posix()] = f
for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'lean-path.txt']:
    mapping[name] = p / name
for asset in checkpoint['archive']['assets']:
    f = p / 'cache-bundle' / asset['name']
    assert f.stat().st_size == asset['bytes']
    assert hashlib.sha256(f.read_bytes()).hexdigest() == asset['sha256']
    mapping['bundle/' + asset['name']] = f
assert hashlib.sha256((p / 'cache-bundle/manifest.json').read_bytes()).hexdigest() == checkpoint['archive']['manifest_sha256']
members = []
with tarfile.open(p / 'export.tar.gz', 'w:gz') as tar:
    for name, f in sorted(mapping.items()):
        assert f.is_file() and not f.is_symlink(), str(f)
        assert not name.endswith('.olean'), name
        raw = f.read_bytes()
        entry = tarfile.TarInfo(name)
        entry.size, entry.mode, entry.mtime = len(raw), 0o644, 0
        tar.addfile(entry, io.BytesIO(raw))
        members.append({'path': name, 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()})
f = p / 'export.tar.gz'
with tarfile.open(f, 'r:gz') as tar:
    assert tar.getnames() == [x['path'] for x in members]
    for member in members:
        raw = tar.extractfile(member['path']).read()
        assert len(raw) == member['bytes']
        assert hashlib.sha256(raw).hexdigest() == member['sha256']
index = {'source_workroot': str(p), 'path': str(f), 'bytes': f.stat().st_size,
         'sha256': hashlib.sha256(f.read_bytes()).hexdigest(), 'member_count': len(members),
         'members': members}
(p / 'EXPORT_INDEX.json').write_text(json.dumps(index, indent=2) + '\n')
print(json.dumps(index))
