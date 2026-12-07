from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import time
import zipfile

ROOT = Path('/workspace/c-f086-w-physical-family-W-20261207')
PREVIOUS = Path('/workspace/c-f086-w-physical-family-20261207')
PROJECT = Path('/workspace/goldbach-line-c')
NAMES = ['P5OriginalWPhysicalAtomFamilyW']
TOOLS = {
    'lean_cache.py': '2b13fe9afbd64a12799e0a1dac8b7e501efdd95e0cea20bd72a5d0f719ac6cd5',
    'lean_cache_imports.lean': '881ac1704a72e7ed24d3b433e4f7844f4863aebac1f2cd87b7809c63e443a087',
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


assert json.loads((ROOT / 'audit-receipt.json').read_text())['exit'] == 0
assert all(r['exit'] == 0 for r in json.loads((ROOT / 'kernel-receipt.json').read_text()))
for row in json.loads((ROOT / 'final-compile-receipts.json').read_text()):
    assert row['exit'] == 0
    assert row['source_sha256'] == sha(ROOT / 'src/ImbalancedChen' / (row['module'] + '.lean'))
    assert row['olean_sha256'] == sha(ROOT / 'lib/ImbalancedChen' / (row['module'] + '.olean'))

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
config['evidence'] = [
    'round:' + rel for rel in [
        'evidence', 'lean-path.txt', 'resolved-source-object-manifest.json',
        'src/AuditWPhysicalFamilyW.lean', 'src/ResolveWPhysicalFamilyWImports.lean',
        'final-compile-receipts.json', 'kernel-receipt.json',
        'audit-receipt.json', 'resolution-receipt.json',
        'direct-dependency-edges.json', 'logs/audit.log', 'logs/resolution.log',
        'compile-attempts.json', 'logs/compile1.log', 'logs/compile2.log',
        'logs/P5OriginalWWholeAtomGeometry.current-kernel.log',
        'logs/P5OriginalWPhysicalAtomFamilyW.kernel.log',
    ]
]
write(ROOT / 'lean-cache.json', config)
write(ROOT / 'evidence/prerequisites.json', {
    'base_commit': '6ca67fed3af116a1303fc97b8ebfae52f33139e3',
    'previous_archive': 'f086-w-physical-family-20261207.zip',
    'previous_archive_sha256': '0626b98b0d160aee0be560d01111f705225c4d10e7c9772ced726ee28bf76bab',
    'previous_manifest_sha256': '79e2a2592367372ba66a8d55241bb18c718dc6efad6d3814d2e695d7a37471bd',
    'additional_dependencies': 'Recorded preexisting C/B objects and pinned Lean/mathlib environment.',
    'scope': 'Incremental selected object for the one new module; not a complete production DAG or a clean rebuild of all imports.',
    'cache_tool_commit': 'aa43d92eeedb77234f4ab1a4be7aad9dab27341e',
    'cache_tool_sha256': TOOLS,
})

gates = []


def run(gate, cmd, *, cwd=PROJECT, env=None, timeout=300):
    started = time.time()
    result = subprocess.run(cmd, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    log = ROOT / 'logs' / (gate + '.log')
    log.write_text(result.stdout)
    row = {'gate': gate, 'command': cmd, 'cwd': str(cwd), 'exit': result.returncode,
           'seconds': time.time() - started, 'log_sha256': sha(log)}
    gates.append(row)
    write(ROOT / 'cache-gates.json', gates)
    print(json.dumps(row), flush=True)
    if result.returncode:
        print(result.stdout[-20000:], flush=True)
        raise RuntimeError(gate)
    return result.stdout


tool = str(ROOT / 'cache-tools/lean_cache.py')
base = ['python3', tool]
bundle = str(ROOT / 'cache-bundle')
run('cache-backup', base + ['backup', '--project', str(PROJECT), '--config', str(ROOT / 'lean-cache.json'),
    '--lean', '/opt/lean/bin/lean', '--output', bundle, '--chunk-mib', '64',
    '--report', str(ROOT / 'cache-backup-report.json')])
manifest_hash = sha(ROOT / 'cache-bundle/manifest.json')
run('cache-inspect', base + ['inspect', '--bundle', bundle, '--manifest-sha256', manifest_hash,
    '--report', str(ROOT / 'cache-inspect-report.json')])

restored = Path(tempfile.mkdtemp(prefix='c-f086-w-physical-family-W-restore-20261207.', dir='/workspace'))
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
    if path.is_file():
        target = restored / 'lib/ImbalancedChen' / path.name
        if not target.exists():
            target.symlink_to(path.resolve())
            linked += 1

original_path = (ROOT / 'lean-path.txt').read_text().strip().split(':')
assert original_path[0] == str(ROOT / 'lib')
restored_path = ':'.join([str(restored / 'lib')] + original_path[1:])
(restored / 'restored-lean-path.txt').write_text(restored_path + '\n')
env = {**os.environ, 'LEAN_PATH': restored_path}
resolved_output = run('restored-resolution', ['/opt/lean/bin/lean', '--deps', 'ResolveWPhysicalFamilyWImports.lean'],
    cwd=restored / 'src', env=env)
original_objects = json.loads((ROOT / 'resolved-source-object-manifest.json').read_text())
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
    objects.append({'module': item['module'], 'path': str(path), 'resolved_path': str(path.resolve()),
                    'sha256': sha(path), 'restored_from_archive': name in NAMES})

audit_output = run('restored-audit', ['/opt/lean/bin/lean', '-DwarningAsError=true', 'AuditWPhysicalFamilyW.lean'],
    cwd=restored / 'src', env=env)
assert hashlib.sha256(audit_output.encode()).hexdigest() == sha(ROOT / 'logs/audit.log')
run('restored-kernel', ['/opt/lean/bin/leanchecker', '--verbose',
    'ImbalancedChen.P5OriginalWPhysicalAtomFamilyW'], cwd=restored / 'src', env=env)

acceptance = {
    'status': 'PASS', 'restore_directory': str(restored), 'requires_prior_donor_objects': True,
    'manifest_sha256': manifest_hash, 'restored_resolved_objects': objects,
    'linked_preexisting_dependency_sidecars': linked, 'lean_path': restored_path,
    'import_exit': 0, 'kernel_exit': 0, 'audit_output_byte_identical': True,
    'archive_scope': 'explicit_selected_files', 'new_olean_modules': 1,
    'all_imports_rebuilt': False, 'release_published': False,
    'release_blocker': 'The current compiler public GitHub API probe failed DNS resolution (task 71ac21299da64cabaac78144ebf9a3b6). The connector supports Git commits but no callable Release/binary-asset upload; the prior browser login request was rejected by auto-review and no renewed login was attempted.',
}
write(ROOT / 'restore-acceptance.json', acceptance)

archive = ROOT / 'f086-w-physical-family-W-20261207.zip'
assert not archive.exists()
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
        'Incremental accepted F086 C fixed-rank original physical family / W representation checkpoint.\n'
        'The cache bundle contains the actual new .olean/.ilean object, exact sources and audit receipts.\n'
        'Restore with the included unchanged lean_cache.py and remapped root config.\n'
        'This selected-file archive requires the previous C/B donor objects and the locked compiler/package environment.\n'
        'Standalone fresh-DAG rebuild and original formula/terminal closure are not claimed.\n')
metadata = {'file': str(archive), 'sha256': sha(archive), 'bytes': archive.stat().st_size,
            'manifest_sha256': manifest_hash,
            'archived_files': len(json.loads((ROOT / 'cache-bundle/manifest.json').read_text())['entries']),
            'new_olean_modules': 1, 'restore_directory': str(restored)}
write(ROOT / 'archive-metadata.json', metadata)
print('CACHE_RESTORE_ARCHIVE_PASS ' + json.dumps(metadata), flush=True)
