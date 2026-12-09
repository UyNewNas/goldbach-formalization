"""Export verified row53 delta evidence and actual bundle assets, without rebuilding imports.

Usage: python3 export.py WORKROOT
Evidence destination: F031Prefix15D10ReuseAcceptance20261208.
"""
import pathlib, json, hashlib, tarfile, io, sys

assert len(sys.argv) == 2, 'export.py WORKROOT'
p = pathlib.Path(sys.argv[1]).resolve()
setup = json.loads((p / 'SETUP.json').read_text())
assert str(p) == setup['workroot']
assert setup['source_parent_commit'] == '8148526b703b8caae6280911f9c9724b153d6d3d'
assert setup['old_objects_rebuilt'] == 0 and not setup['prior_object_pin_mismatches']
validation = json.loads((p / 'VALIDATION.json').read_text())
assert validation['status'] == 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW53_D10_REUSE_AND_PREFIX15_CONSUMERS'
assert validation['workroot'] == str(p)
assert validation['numeric_geometry_acceptance_task_id'] != 'PENDING_ACTUAL_TASK_ID'
assert validation['scope']['new_trial2_row_ids'] == [53]
assert validation['scope']['remaining_dfs_integrals'] == 11293
assert validation['scope']['next_source_row_id'] == 14
successful_raw = sorted({x['raw_log_file'] for x in validation['phases']})
assert successful_raw
rejected = validation['rejected_attempts']
failed_raw = [item['file'] for item in rejected]
assert len(set(failed_raw)) == len(failed_raw)
assert not set(successful_raw) & set(failed_raw)
for name in successful_raw + failed_raw:
    assert not pathlib.Path(name).is_absolute() and '..' not in pathlib.Path(name).parts, name
checkpoint = json.loads((p / 'CHECKPOINT.json').read_text())
assert checkpoint['status'] == 'DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS'
assert all(x['exit_code'] == 0 for x in checkpoint['phases'])
old = json.loads((p / 'PRIOR_IMPORT_BINDING.json').read_text())['objects']
imports = json.loads((p / 'IMPORT_IDENTITY.json').read_text())['project_objects']
assert len(old) == len({x['module'] for x in old}) == 88
assert len(imports) == len({x['module'] for x in imports})
assert checkpoint['shared_imports_borrowed'] == len(old)
assert checkpoint['actual_import_object_hashes_matched'] == len(imports)
assert not checkpoint['standalone_complete_environment']
assert checkpoint['old_objects_rebuilt'] == 0
MODULES = ['ImbalancedChen.P2OriginalCompactPrimitive2DRow53D10',
           'ImbalancedChen.P4AOriginalCompactPrefix15Split', 'Prefix15Acceptance']
expected = json.loads((p / 'NEW_OBJECT_IDENTITIES.json').read_text())
assert len(expected) == 3 and {x['module'] for x in expected} == set(MODULES)
by_module = {x['module']: x for x in expected}
assert validation['new_objects'] == expected
assert len(checkpoint['restored_new_objects']) == len(expected)
assert {x['module'] for x in imports} == {x['module'] for x in old} | set(MODULES[:2])
assert len(imports) == len(old) + len(MODULES[:2])
assert validation['imports']['count'] == len(imports)
assert validation['imports']['prior_round_pins_matched'] == len(old)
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
assert checkpoint['existing_private_name_tooling_files_rechecked'] == len(tooling)
assert checkpoint['existing_private_name_tooling_identities_rechecked'] == tooling
restored = {x['module']: x for x in checkpoint['restored_new_objects']}
assert set(restored) == set(MODULES)
for module, item in by_module.items():
    assert restored[module]['sha256'] == item['object_sha256'], module
    assert restored[module]['bytes'] == item['object_bytes'], module
    assert restored[module]['ordinary_file'] is True, module
names = ['VALIDATION.json', 'IMPORT_IDENTITY.json', 'NEW_OBJECT_IDENTITIES.json', 'AXIOMS.json',
         'DAG_SUMMARY.json', 'PRIOR_IMPORT_BINDING.json', 'SETUP.json', 'SCOPE_AUDIT.json',
         'SCOPE_VALIDATION_BINDING.json', 'PRECHECK.md', 'ROW53_REUSE_SCREEN.json',
         'ROW53_SOURCE_IDENTITY.json', 'ROW53_GEOMETRY_PRECHECK.json',
         'ROW53_GEOMETRY_SOURCE_IDENTITY.json', 'COST_FRONTIER.md',
         'EXISTING_PRIVATE_TOOLING.json',
         'ARCHIVE.json', 'BACKUP_REPORT.json', 'CONTROL_IDENTITY.json', 'CHECKPOINT.json',
         'RESTORE_RAW.json', 'cache-profile.json', 'declaration-dag.json.gz',
         'setup_at_run.py', 'postprocess_at_run.py', 'run_modules.py',
         'backup_restore.py', 'export.py', 'bind_scope.py']
names += successful_raw + failed_raw + transport_names
mapping = {name: p / name for name in names}
accepted_by_phase = {(x['module'], x['phase']): x for x in validation['phases']}
assert len(accepted_by_phase) == len(validation['phases']) == 2 * len(expected)
assert set(accepted_by_phase) == {(module, phase) for module in MODULES for phase in ['strict', 'kernel']}
phases = []
for name in successful_raw:
    records = json.loads((p / name).read_text())['phases']
    assert records and all(x['exit_code'] == 0 for x in records), name
    for phase in records:
        item = by_module[phase['module']]
        assert phase['source_sha256'] == item['source_sha256'], name
        assert phase['object_sha256'] == item['object_sha256'], name
        summary = accepted_by_phase[(phase['module'], phase['phase'])]
        assert summary['raw_log_file'] == name
        for key in ['exit_code', 'source_sha256', 'object_sha256', 'object_bytes', 'command', 'cwd', 'seconds']:
            assert summary[key] == phase[key], (name, key)
        assert hashlib.sha256(phase['log'].encode()).hexdigest() == summary['log_sha256'], name
    phases += records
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
assert checkpoint['rejected_attempt_sources_verified'] == rejected_source_checks
for module in MODULES:
    f = (p / 'src' / pathlib.Path(*module.split('.'))).with_suffix('.lean')
    assert f.stat().st_size == by_module[module]['source_bytes']
    assert hashlib.sha256(f.read_bytes()).hexdigest() == by_module[module]['source_sha256']
    mapping[f.name] = f
# Export every local evidence document and script; the output index cannot index itself.
for pattern in ['*.json', '*.md', '*.py']:
    for f in sorted(p.glob(pattern)):
        if f.name != 'EXPORT_INDEX.json':
            mapping[f.name] = f
directories = ['metrics', 'tools'] + (['attempts'] if rejected else [])
if (p / 'prechecks').exists():
    directories.append('prechecks')
for directory in directories:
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
index = {'evidence_directory': 'F031Prefix15D10ReuseAcceptance20261208',
         'standalone_complete_environment': False,
         'source_workroot': str(p), 'path': str(f), 'bytes': f.stat().st_size,
         'sha256': hashlib.sha256(f.read_bytes()).hexdigest(), 'member_count': len(members),
         'members': members}
(p / 'EXPORT_INDEX.json').write_text(json.dumps(index, indent=2) + '\n')
print(json.dumps(index))
