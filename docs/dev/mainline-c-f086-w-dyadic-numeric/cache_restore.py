"""Single-object W dyadic/numeric archive and isolated-restore driver.

Adapted from the accepted C14 single-object procedure. The unchanged
lean_cache.py at aa43d92eeedb77234f4ab1a4be7aad9dab27341e performs
backup, inspect, restore and verify. No proof or inherited object is
compiled by this driver. C14 remains the unchanged dependency donor.

The three EXPECTED hashes must be pinned from the first accepted C15
source/object record before execution. This preparation does not run the
archive, restore, Lean audit, or kernel gates.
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

ROOT = Path('/workspace/c-f086-w-dyadic-numeric-20261208-v2')
PREVIOUS = Path('/workspace/c-f086-w-mesh-numeric-20261208')
PROJECT = Path('/workspace/goldbach-line-c')
NAME = 'P5OriginalWDyadicNumericGates'
MODULE = 'ImbalancedChen.' + NAME
NAMES = [NAME]
EXPECTED = {
    'source_sha256': 'b4ec10fe336d0b100a09d393d781d15c2dd0899b7849e09a13cdc7ca67e02b52',
    'olean_sha256': 'ca14e5d47e024119d74bd2168ec2528fdcdb1fc31a0ce781ee6c49a19aba1269',
    'ilean_sha256': '8b5dae102c870bd3d2f931a1d7a502b808b841fde5167fe5d885e251d9028d73',
}
EXPECTED_MODULES = {
    MODULE,
    'ImbalancedChen.P5OriginalWMeshNumericGates',
    'ImbalancedChen.P5OriginalWPhysicalDyadic',
    'ImbalancedChen.P5UniqueHalfOpenDyadicFactors',
    'ImbalancedChen.Part3DistributionTargets',
    'ImbalancedChen.P5ZU1011OriginalFifteenMediumNumericGates',
    'ImbalancedChen.P5OriginalWPhysicalCoprime',
    'ImbalancedChen.P5OriginalWPhysicalSupport',
    'ImbalancedChen.P5OriginalWScalarNorm',
    'ImbalancedChen.P5OriginalWAllRankMesh',
    'ImbalancedChen.P5OriginalWUniformRankMesh',
    'ImbalancedChen.P5OriginalWPhysicalAtomFamilyW',
    'ImbalancedChen.P5OriginalPresievedRoughRank',
    'ImbalancedChen.ActualRoughVectorEndpointBudget',
    'ImbalancedChen.P5OriginalPresievedRoughPrimeSlots',
    'ImbalancedChen.P4ASpliceDifferenceLowerModulus',
    'ImbalancedChen.P5ZU1011OriginalSixteenNearCapBoxProfiles',
    'ImbalancedChen.P5ZU1011OriginalSixteenBoxCertificates',
    'ImbalancedChen.P5OriginalCommonBetaActualParameters',
    'ImbalancedChen.LogPrimeBoxMesh',
    'ImbalancedChen.P5OriginalWWholeAtomGroups',
    'ImbalancedChen.P5OriginalWWholeAtomNormalized',
    'ImbalancedChen.Part3ActualWResidualCompletion',
    'ImbalancedChen.Part3ActualWThreeCapacityRun',
    'ImbalancedChen.P5OriginalWWholeAtomMediumGates',
    'ImbalancedChen.P5SelectedRealWholeAtomGroups',
    'ImbalancedChen.P5PresievedFineLabelPrimeBoxes',
    'ImbalancedChen.ActualFrozenSlotCoefficientRegrouping',
    'ImbalancedChen.ActualSmallRosser',
    'ImbalancedChen.SmallRoughAttachment',
    'ImbalancedChen.P5OriginalWWholeAtomGeometry',
    'ImbalancedChen.P5PresievedRoughGateMeshReserve',
    'ImbalancedChen.P5OriginalPresievedOuterAtomArithmetic',
}
RUNTIME_ONLY = {
    'ImbalancedChen.ActualSmallRosser',
    'ImbalancedChen.SmallRoughAttachment',
    'ImbalancedChen.Part3DistributionTargets',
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
    assert not (ROOT / relative).is_symlink(), relative
receipts = json.loads((ROOT / 'replay-receipts.json').read_text())
assert {row['gate'] for row in receipts} == {'compile', 'audit', 'resolution', 'kernel'}
assert len(receipts) == 4
correction = json.loads((ROOT / 'evidence/audit-harness/correction-1.json').read_text())
assert correction['status'] == 'PASS' and correction['proof_objects_recompiled'] == 0
assert correction['audit_harness_corrections'] == 1 and correction['source_attempt'] == 2
assert correction['receipt']['exit'] == 0
assert correction['receipt']['log_sha256'] == sha(ROOT / correction['audit_log_path'])
assert correction['driver_sha256'] == sha(ROOT / correction['driver_path'])
for key in EXPECTED:
    assert correction[key] == EXPECTED[key]
for row in receipts:
    assert row['exit'] == 0, row
    assert row['log_sha256'] == sha(ROOT / 'logs' / (row['gate'] + '.log')), row['gate']

original_sources = json.loads((ROOT / 'resolved-source-object-manifest.json').read_text())
original_objects = json.loads((ROOT / 'resolved-runtime-object-manifest.json').read_text())
assert len(EXPECTED_MODULES) == 33 and len(RUNTIME_ONLY) == 3
assert len(original_objects) == 33
assert {row['module'] for row in original_objects} == EXPECTED_MODULES
assert len(original_sources) == 30
assert {row['module'] for row in original_sources} == EXPECTED_MODULES - RUNTIME_ONLY
assert all(row['source_object_binding'] is True for row in original_sources)
assert {row['module'] for row in original_objects if not row['source_object_binding']} == RUNTIME_ONLY
objects_by_module = {row['module']: row for row in original_objects}
for row in original_sources:
    assert row['object_sha256'] == objects_by_module[row['module']]['object_sha256']
new_object = objects_by_module[MODULE]
assert new_object['object_sha256'] == EXPECTED['olean_sha256']
assert json.loads((PREVIOUS / 'restore-acceptance.json').read_text())['status'] == 'PASS'

archive = ROOT / 'f086-w-dyadic-numeric-20261208.zip'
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
    'evidence', 'lean-path.txt',
    'resolved-source-object-manifest.json', 'resolved-runtime-object-manifest.json',
    'src/AuditWDyadicNumericGates.lean', 'src/AuditWDyadicNumericGatesFullPrint.lean',
    'src/ResolveWDyadicNumericGatesImports.lean',
    'replay-receipts.json', 'replay-result.json', 'direct-dependency-edges.json',
    'logs/compile.log', 'logs/audit.log', 'logs/audit-complete.log', 'logs/resolution.log', 'logs/kernel.log',
    'replay.py', 'admission.json', 'candidate-manifest.json', 'cache_restore.py', 'bind_sources.py',
    'audit_correction.py', 'audit-correction-run.json',
]
for relative in evidence_files:
    assert (ROOT / relative).exists(), relative
# The replay and binding evidence are mandatory above. Preserve any
# separately staged source-review receipts as bytes, without proof credit.
for relative in [
    'first-acceptance.json', 'scope-review.md', 'candidate-scope-review.md',
    'dyadic-reuse-review.md', 'consumer-review.md',
]:
    if (ROOT / relative).is_file():
        evidence_files.append(relative)
config['evidence'] = ['round:' + relative for relative in evidence_files]
original_path = (ROOT / 'lean-path.txt').read_text().strip().split(':')
configured_path = [str(Path(config['roots'][root]) / relative)
                   for root, relative in (entry.split(':', 1) for entry in config['search_path'])]
assert configured_path == original_path, 'Archive search path differs from the actual dyadic/numeric build.'
write(ROOT / 'lean-cache.json', config)
write(ROOT / 'evidence/prerequisites.json', {
    'base_commit': '3ef1bcc85c9b992a0b1f55ec996582b036de7100',
    'previous_archive': 'f086-w-mesh-numeric-20261208.zip',
    'previous_archive_sha256': '4b06a273c33663f357a151f5a7969de5a81796ccc404d2ffbb2bef7f54d03d6d',
    'previous_manifest_sha256': 'eb11194e89c31ca6c1a53a434f28c8b884323f8d77aa7557b81d177d1f96c711',
    'additional_dependencies': 'Recorded preexisting C14/C13/C12/C11/C10/C8/C7/C6/C/B objects and pinned Lean/mathlib environment.',
    'scope': 'Incremental same-mesh W all-bank dyadic numeric adapter object only; not a complete production DAG or a clean rebuild of all imports.',
    'cache_tool_commit': 'aa43d92eeedb77234f4ab1a4be7aad9dab27341e',
    'cache_tool_sha256': TOOLS,
    'runtime_only_donors': sorted(RUNTIME_ONLY),
    'named_source_object_pairs_bound': 30,
    'named_runtime_objects_checked': 33,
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
manifest_file = ROOT / 'cache-bundle/manifest.json'
manifest_hash = sha(manifest_file)
manifest = json.loads(manifest_file.read_text())
assert {entry['path'] for entry in manifest['entries'] if entry['path'].endswith('.olean')} == {
    'round/lib/ImbalancedChen/' + NAME + '.olean'}
assert {entry['path'] for entry in manifest['entries'] if entry['path'].endswith('.ilean')} == {
    'round/lib/ImbalancedChen/' + NAME + '.ilean'}
run('cache-inspect', base + ['inspect', '--bundle', bundle, '--manifest-sha256', manifest_hash,
    '--report', str(ROOT / 'cache-inspect-report.json')])

restored = Path(tempfile.mkdtemp(prefix='c-f086-w-dyadic-numeric-restore-20261208.', dir='/workspace'))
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
resolved_output = run('restored-resolution',
    ['/opt/lean/bin/lean', '--deps', 'ResolveWDyadicNumericGatesImports.lean'],
    cwd=restored / 'src', env=env)
objects = []
for item in original_objects:
    name = item['module'].split('.')[-1]
    paths = [Path(p.strip()) for p in resolved_output.splitlines()
             if p.strip().endswith('/' + name + '.olean')]
    assert len(paths) == 1, paths
    path = paths[0]
    assert path == restored / 'lib/ImbalancedChen' / (name + '.olean'), path
    assert sha(path) == item['object_sha256']
    if name in NAMES:
        assert path.resolve().is_relative_to(restored)
        assert not path.is_symlink()
        restored_source = restored / 'src/ImbalancedChen' / (name + '.lean')
        restored_ilean = restored / 'lib/ImbalancedChen' / (name + '.ilean')
        assert sha(restored_source) == EXPECTED['source_sha256']
        assert sha(restored_ilean) == EXPECTED['ilean_sha256']
        assert not restored_source.is_symlink()
        assert not restored_ilean.is_symlink()
    else:
        assert path.is_symlink(), 'Inherited object must be reused: ' + str(path)
    objects.append({'module': item['module'], 'path': str(path), 'resolved_path': str(path.resolve()),
                    'sha256': sha(path), 'restored_from_archive': name in NAMES})

run('restored-audit', ['/opt/lean/bin/lean', '-DwarningAsError=true', 'AuditWDyadicNumericGatesFullPrint.lean'],
    cwd=restored / 'src', env=env)
assert sha(ROOT / 'logs/restored-audit.log') == sha(ROOT / 'logs/audit-complete.log')
run('restored-kernel', ['/opt/lean/bin/leanchecker', '--verbose', MODULE],
    cwd=restored / 'src', env=env)
assert sha(ROOT / 'logs/restored-kernel.log') == sha(ROOT / 'logs/kernel.log')

acceptance = {
    'status': 'PASS', 'restore_directory': str(restored), 'requires_prior_donor_objects': True,
    'manifest_sha256': manifest_hash, 'restored_resolved_objects': objects,
    'linked_preexisting_dependency_entries': linked, 'lean_path': restored_path,
    'import_exit': 0, 'kernel_exit': 0, 'audit_output_byte_identical': True, 'audit_reference_log': 'logs/audit-complete.log',
    'audit_reference_task_id': correction['task_id'], 'audit_harness_corrections': 1,
    'kernel_output_byte_identical': True,
    'archive_scope': 'explicit_selected_files', 'new_olean_modules': 1,
    'all_imports_rebuilt': False, 'release_published': False,
    'named_source_object_pairs_bound': 30, 'named_runtime_objects_checked': 33,
    'runtime_only_donors': sorted(RUNTIME_ONLY),
    'inherited_runtime_only_donors': sorted(RUNTIME_ONLY),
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
        'Incremental accepted F086 original W all-bank dyadic strict numeric gates on the same C14 mesh, preserving the complete C14 family and conclusions.\n'
        'The cache bundle contains one actual new dyadic/numeric .olean/.ilean, exact source, drivers and audit evidence.\n'
        'Restore with the included unchanged lean_cache.py and remapped root config.\n'
        'This selected-file archive requires the previous C14/C13/C12/C11/C10/C8/C7/C6/C/B donor objects and the locked compiler/package environment.\n'
        'The 32 inherited named objects are reused without recompilation; only the one new module is archived as regular object files.\n'
        'Standalone fresh-DAG rebuild, full Medium/analytic estimates and original formula/terminal closure are not claimed.\n')
metadata = {'file': str(archive), 'sha256': sha(archive), 'bytes': archive.stat().st_size,
            'manifest_sha256': manifest_hash,
            'archived_files': len(manifest['entries']),
            'new_olean_modules': 1, 'restore_directory': str(restored)}
write(ROOT / 'archive-metadata.json', metadata)
print('CACHE_RESTORE_ARCHIVE_PASS ' + json.dumps(metadata), flush=True)
