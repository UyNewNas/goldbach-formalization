"""C7-only archive/restore driver, adapted from the accepted C6 procedure.

The unchanged lean_cache.py at aa43d92eeedb77234f4ab1a4be7aad9dab27341e
performs backup, inspect, restore and verify. This driver does not compile
any proof or rebuild inherited dependencies.
"""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import time
import zipfile

ROOT = Path('/workspace/c-f086-w-uniform-rank-mesh-20261208')
PREVIOUS = Path('/workspace/c-f086-w-physical-family-W-20261207')
PROJECT = Path('/workspace/goldbach-line-c')
NAME = 'P5OriginalWUniformRankMesh'
MODULE = 'ImbalancedChen.' + NAME
NAMES = [NAME]
EXPECTED = {
    'source_sha256': '772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2',
    'olean_sha256': 'd6128db56eb830f7d0b889eb164002cd00385704bf023c014bd778e492f144e5',
    'ilean_sha256': '1923fbc9e7fb0523c50c1bd19ed59f2d4df717df24b2a6b0ef928e575cdca31d',
}
EXPECTED_MODULES = {
    MODULE,
    'ImbalancedChen.P5OriginalPresievedRoughRank',
    'ImbalancedChen.ActualRoughVectorEndpointBudget',
    'ImbalancedChen.P5OriginalPresievedRoughPrimeSlots',
    'ImbalancedChen.P4ASpliceDifferenceLowerModulus',
    'ImbalancedChen.P5ZU1011OriginalSixteenNearCapBoxProfiles',
    'ImbalancedChen.P5ZU1011OriginalSixteenBoxCertificates',
    'ImbalancedChen.P5OriginalCommonBetaActualParameters',
    'ImbalancedChen.LogPrimeBoxMesh',
    'ImbalancedChen.P5OriginalWPhysicalAtomFamilyW',
}
TOOLS = {
    'lean_cache.py': '2b13fe9afbd64a12799e0a1dac8b7e501efdd95e0cea20bd72a5d0f719ac6cd5',
    'lean_cache_imports.lean': '881ac1704a72e7ed24d3b433e4f7844f4863aebac1f2cd87b7809c63e443a087',
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


result = json.loads((ROOT / 'replay-result.json').read_text())
assert result['status'] == 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING'
assert result['module'] == MODULE
for key, relative in [
    ('source_sha256', 'src/ImbalancedChen/' + NAME + '.lean'),
    ('olean_sha256', 'lib/ImbalancedChen/' + NAME + '.olean'),
    ('ilean_sha256', 'lib/ImbalancedChen/' + NAME + '.ilean'),
]:
    assert result[key] == EXPECTED[key] == sha(ROOT / relative), key
receipts = json.loads((ROOT / 'replay-receipts.json').read_text())
assert {row['gate'] for row in receipts} == {'compile', 'audit', 'resolution', 'kernel'}
assert len(receipts) == 4
for row in receipts:
    assert row['exit'] == 0, row
    assert row['log_sha256'] == sha(ROOT / 'logs' / (row['gate'] + '.log')), row['gate']

original_objects = json.loads((ROOT / 'resolved-source-object-manifest.json').read_text())
assert len(original_objects) == len(EXPECTED_MODULES)
assert {row['module'] for row in original_objects} == EXPECTED_MODULES
new_object = next(row for row in original_objects if row['module'] == MODULE)
assert new_object['object_sha256'] == EXPECTED['olean_sha256']
archive = ROOT / 'f086-w-uniform-rank-mesh-20261208.zip'
assert not archive.exists(), 'Inspect a previous archive attempt before rerunning.'
assert not (ROOT / 'cache-bundle').exists(), 'Inspect a previous cache attempt before rerunning.'

(ROOT / 'cache-tools').mkdir(exist_ok=True)
for name, digest in TOOLS.items():
    old = PREVIOUS / 'cache-tools' / name
    assert sha(old) == digest
    shutil.copyfile(old, ROOT / 'cache-tools' / name)
    assert sha(ROOT / 'cache-tools' / name) == digest

config = json.loads((PREVIOUS / 'lean-cache.json').read_text())
config['roots']['round'] = str(ROOT)
config['search_path'] = ['round:lib'] + [
    'external:' + PREVIOUS.name + '/' + p.split(':', 1)[1]
    if p.startswith('round:') else p for p in config['search_path']
]
config['source_roots'] = ['round:src']
config['modules'] = []
config['include'] = [
    'round:' + rel
    for name in NAMES
    for rel in ['lib/ImbalancedChen/' + name + '.olean',
                'lib/ImbalancedChen/' + name + '.ilean',
                'src/ImbalancedChen/' + name + '.lean']
]
evidence_files = [
    'evidence', 'lean-path.txt', 'resolved-source-object-manifest.json',
    'src/AuditWUniformRankMesh.lean', 'src/ResolveWUniformRankMeshImports.lean',
    'replay-receipts.json', 'replay-result.json', 'direct-dependency-edges.json',
    'logs/compile.log', 'logs/audit.log', 'logs/resolution.log', 'logs/kernel.log',
    'replay.py', 'candidate-manifest.json', 'cache_restore.py',
]
for relative in evidence_files:
    assert (ROOT / relative).exists(), relative
config['evidence'] = ['round:' + relative for relative in evidence_files]
original_path = (ROOT / 'lean-path.txt').read_text().strip().split(':')
configured_path = [str(Path(config['roots'][root]) / relative)
                   for root, relative in (entry.split(':', 1) for entry in config['search_path'])]
assert configured_path == original_path, 'Archive search path differs from the actual C7 build.'
write(ROOT / 'lean-cache.json', config)
write(ROOT / 'evidence/prerequisites.json', {
    'base_commit': '6031f6358111c5758add1e770a9caf035b2d8f0b',
    'previous_archive': 'f086-w-physical-family-W-20261207.zip',
    'previous_archive_sha256': '5eec18e66018761463044b0c7b053a9dae3adae12cef0f96f61410836661992e',
    'previous_manifest_sha256': '8bcf3d789070b1af0f4f7aaf3bf203932d55aaf2200d892f960656eb04543d0e',
    'additional_dependencies': 'Recorded preexisting C/B objects and pinned Lean/mathlib environment.',
    'scope': 'Incremental selected C7 object only; not a complete production DAG or a clean rebuild of all imports.',
    'cache_tool_commit': 'aa43d92eeedb77234f4ab1a4be7aad9dab27341e',
    'cache_tool_sha256': TOOLS,
})

gates = []


def run(gate, cmd, *, cwd=PROJECT, env=None, timeout=300):
    started = time.time()
    completed = subprocess.run(cmd, cwd=cwd, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    log = ROOT / 'logs' / (gate + '.log')
    log.write_text(completed.stdout)
    row = {'gate': gate, 'command': cmd, 'cwd': str(cwd), 'exit': completed.returncode,
           'seconds': time.time() - started, 'log_sha256': sha(log)}
    gates.append(row)
    write(ROOT / 'cache-gates.json', gates)
    print(json.dumps(row), flush=True)
    if completed.returncode:
        print(completed.stdout[-20000:], flush=True)
        raise RuntimeError(gate)
    return completed.stdout


tool = str(ROOT / 'cache-tools/lean_cache.py')
base = ['python3', tool]
bundle = str(ROOT / 'cache-bundle')
run('cache-backup', base + ['backup', '--project', str(PROJECT), '--config', str(ROOT / 'lean-cache.json'),
    '--lean', '/opt/lean/bin/lean', '--output', bundle, '--chunk-mib', '64',
    '--report', str(ROOT / 'cache-backup-report.json')])
manifest_hash = sha(ROOT / 'cache-bundle/manifest.json')
run('cache-inspect', base + ['inspect', '--bundle', bundle, '--manifest-sha256', manifest_hash,
    '--report', str(ROOT / 'cache-inspect-report.json')])

restored = Path(tempfile.mkdtemp(prefix='c-f086-w-uniform-rank-mesh-restore-20261208.', dir='/workspace'))
restore_config = dict(config)
restore_config['roots'] = {**config['roots'], 'round': str(restored)}
write(ROOT / 'cache-restore-config.json', restore_config)
for action in ['restore', 'verify']:
    run('cache-' + action, base + [action, '--project', str(PROJECT),
        '--config', str(ROOT / 'cache-restore-config.json'), '--lean', '/opt/lean/bin/lean',
        '--bundle', bundle, '--manifest-sha256', manifest_hash,
        '--report', str(ROOT / ('cache-' + action + '-report.json'))])

linked = 0
for path in (PREVIOUS / 'lib/ImbalancedChen').iterdir():
    assert path.name not in {NAME + '.olean', NAME + '.ilean'}, path
    target = restored / 'lib/ImbalancedChen' / path.name
    if not target.exists():
        target.symlink_to(path.resolve(), target_is_directory=path.is_dir())
        linked += 1

assert original_path[0] == str(ROOT / 'lib')
restored_path = ':'.join([str(restored / 'lib')] + original_path[1:])
(restored / 'restored-lean-path.txt').write_text(restored_path + '\n')
env = {**os.environ, 'LEAN_PATH': restored_path}
resolved_output = run('restored-resolution', ['/opt/lean/bin/lean', '--deps', 'ResolveWUniformRankMeshImports.lean'],
    cwd=restored / 'src', env=env)
objects = []
for item in original_objects:
    name = item['module'].split('.')[-1]
    paths = [Path(p.strip()) for p in resolved_output.splitlines()
             if p.strip().endswith('/' + name + '.olean')]
    assert len(paths) == 1, paths
    path = paths[0]
    assert sha(path) == item['object_sha256']
    if name in NAMES:
        assert path.resolve().is_relative_to(restored)
        assert not path.is_symlink()
        restored_source = restored / 'src/ImbalancedChen' / (name + '.lean')
        restored_ilean = restored / 'lib/ImbalancedChen' / (name + '.ilean')
        assert sha(restored_source) == EXPECTED['source_sha256']
        assert sha(restored_ilean) == EXPECTED['ilean_sha256']
        assert not restored_ilean.is_symlink()
    else:
        assert path.is_symlink(), 'Inherited object must be reused: ' + str(path)
    objects.append({'module': item['module'], 'path': str(path), 'resolved_path': str(path.resolve()),
                    'sha256': sha(path), 'restored_from_archive': name in NAMES})

audit_output = run('restored-audit', ['/opt/lean/bin/lean', '-DwarningAsError=true', 'AuditWUniformRankMesh.lean'],
    cwd=restored / 'src', env=env)
assert hashlib.sha256(audit_output.encode()).hexdigest() == sha(ROOT / 'logs/audit.log')
run('restored-kernel', ['/opt/lean/bin/leanchecker', '--verbose', MODULE],
    cwd=restored / 'src', env=env)

acceptance = {
    'status': 'PASS', 'restore_directory': str(restored), 'requires_prior_donor_objects': True,
    'manifest_sha256': manifest_hash, 'restored_resolved_objects': objects,
    'linked_preexisting_dependency_entries': linked, 'lean_path': restored_path,
    'import_exit': 0, 'kernel_exit': 0, 'audit_output_byte_identical': True,
    'archive_scope': 'explicit_selected_files', 'new_olean_modules': 1,
    'all_imports_rebuilt': False, 'release_published': False,
    'release_attempted_this_turn': False, 'release_status': 'NOT_ATTEMPTED_THIS_TURN',
    'original_formula_closures': 0, 'S1_terminal_closures': 0,
}
write(ROOT / 'restore-acceptance.json', acceptance)

with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED, compresslevel=6) as zipped:
    for folder in ['cache-bundle', 'cache-tools']:
        for path in sorted((ROOT / folder).rglob('*')):
            if path.is_file():
                zipped.write(path, path.relative_to(ROOT))
    for name in ['lean-cache.json', 'cache-restore-config.json', 'cache-backup-report.json',
                 'cache-inspect-report.json', 'cache-restore-report.json', 'cache-verify-report.json',
                 'cache-gates.json', 'restore-acceptance.json']:
        zipped.write(ROOT / name, name)
    for path in sorted((ROOT / 'logs').glob('restored-*.log')):
        zipped.write(path, 'restore-logs/' + path.name)
    zipped.writestr('README.txt',
        'Incremental accepted F086 C7 original W rank bound and one mesh before N checkpoint.\n'
        'The cache bundle contains the actual C7 .olean/.ilean, exact source, drivers and audit evidence.\n'
        'Restore with the included unchanged lean_cache.py and remapped root config.\n'
        'This selected-file archive requires the previous C6/C/B donor objects and the locked compiler/package environment.\n'
        'Standalone fresh-DAG rebuild and original formula/terminal closure are not claimed.\n')
metadata = {'file': str(archive), 'sha256': sha(archive), 'bytes': archive.stat().st_size,
            'manifest_sha256': manifest_hash,
            'archived_files': len(json.loads((ROOT / 'cache-bundle/manifest.json').read_text())['entries']),
            'new_olean_modules': 1, 'restore_directory': str(restored)}
write(ROOT / 'archive-metadata.json', metadata)
print('CACHE_RESTORE_ARCHIVE_PASS ' + json.dumps(metadata), flush=True)
