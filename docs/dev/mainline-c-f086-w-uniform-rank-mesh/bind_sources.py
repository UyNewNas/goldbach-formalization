"""Bind this C7 replay to its actual, previously accepted named suppliers.

This verifies the concrete restored objects; it does not rebuild old modules
or claim the full production declaration DAG has been accepted.
"""
from pathlib import Path
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import time

ROOT = Path('/workspace/c-f086-w-uniform-rank-mesh-20261208')
C6 = Path('/workspace/c-f086-w-physical-family-W-20261207')
C5 = Path('/workspace/c-f086-w-physical-family-20261207')
ALL16 = Path('/workspace/c-f086-all16-endpoint-restore-20261207.yTOEbC')
NEAR = Path('/workspace/c-f086-nearcap-convolution-restore-20261206.gE2dHI')
MEDIUM = Path('/workspace/c-f086-presieved-medium-gates-restore-20261207.9iTzIC')
BOX = Path('/workspace/c-f086-w16-fixedcell-20261206.eJb5lq')
B = Path('/workspace/line-b-w627-20261206')
NAME = 'P5OriginalWUniformRankMesh'
NS = 'ImbalancedChen.P5Z.OriginalWUniformRankMesh.'
EVIDENCE = ROOT / 'evidence'
EVIDENCE.mkdir(exist_ok=True)
(EVIDENCE / 'binding-receipts').mkdir(exist_ok=True)
(EVIDENCE / 'bound-sources').mkdir(exist_ok=True)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(path):
    b = path.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def receipt(path, name, expected_sha):
    assert sha(path) == expected_sha, path
    destination = EVIDENCE / 'binding-receipts' / name
    shutil.copyfile(path, destination)
    return json.loads(path.read_text())


all16 = receipt(ALL16 / 'receipt.json', 'all16-endpoint.json',
    '28a8cccb5573f84188c5682e34b17178333e54ad9439ecd00138e74ee56d7d16')
near = receipt(NEAR / 'receipt.json', 'nearcap-convolution.json',
    '8fa3d1e2ca8e6881058a9e8dc0dd3c4bb7591c2144d472034f8d9de82b10d222')
medium = receipt(MEDIUM / 'receipt.json', 'presieved-medium.json',
    '0d54822164163393d5f5be9460c790bca9b8b4c604ac55fcd17e435dfb866eb7')
box = receipt(BOX / 'archive/receipt.json', 'box-certificates.json',
    '05208fb4c56261818e22eba4c562dd814638f7b3b7b20f6bb463576320764fff')
branch = json.loads((EVIDENCE / 'expected-sources.json').read_text())
expected = {row['module']: row for row in branch['modules']}
specs = []


def old(name, data, source_root, receipt_name):
    row, = [r for r in data['modules'] if r['module'] == name]
    assert row['strict'] == 'PASS' and row['kernel'] == 'PASS'
    source = source_root / 'src/ImbalancedChen' / (name + '.lean')
    source_hash = row.get('patched_sha256', row.get('source_sha256'))
    assert sha(source) == source_hash
    compiled_blob = row.get('compiled_source_blob', blob(source))
    assert blob(source) == compiled_blob
    specs.append({'module': 'ImbalancedChen.' + name, 'source_path': str(source),
        'source_sha256': source_hash, 'source_git_blob': compiled_blob,
        'object_sha256': row['olean_sha256'], 'reused': True,
        'binding_basis': 'Historical exact-source strict/kernel receipt; same actual object remeasured.',
        'historical_receipt': 'evidence/binding-receipts/' + receipt_name,
        'historical_kernel_replayed_this_turn': False,
        'historical_direct_imports': row.get('direct_import_objects', [])})


for name in ['P5OriginalPresievedRoughRank', 'P5OriginalPresievedRoughPrimeSlots',
             'P4ASpliceDifferenceLowerModulus']:
    old(name, all16, ALL16, 'all16-endpoint.json')
old('P5ZU1011OriginalSixteenNearCapBoxProfiles', near, NEAR, 'nearcap-convolution.json')
old('P5OriginalCommonBetaActualParameters', medium, MEDIUM, 'presieved-medium.json')
old('P5ZU1011OriginalSixteenBoxCertificates', box, BOX, 'box-certificates.json')

origins_file = B / 'new-object-source-origins.json.gz'
origins = json.loads(gzip.decompress(origins_file.read_bytes()))
origin = origins['ImbalancedChen.ActualRoughVectorEndpointBudget']
assert origin['compile_exit'] == 0
assert origin['source_origin']['git_blob'] == '62775dbc066976070a446d13f11d754c6307fe47'
origin_record = {'container': str(origins_file), 'container_sha256': sha(origins_file),
    'json_key': 'ImbalancedChen.ActualRoughVectorEndpointBudget', 'record': origin,
    'scope': 'Historical compilation provenance for one unchanged imported supplier, not a fresh kernel replay.'}
write(EVIDENCE / 'binding-receipts/rough-vector-origin.json', origin_record)
specs.append({'module': 'ImbalancedChen.ActualRoughVectorEndpointBudget',
    'source_path': str(B / 'src/ImbalancedChen/ActualRoughVectorEndpointBudget.lean'),
    'source_sha256': origin['source_sha256'],
    'source_git_blob': origin['source_origin']['git_blob'],
    'object_sha256': origin['object_sha256'], 'reused': True,
    'binding_basis': 'Historical exact-source compile provenance and unchanged accepted RoughRank direct-import hash.',
    'historical_receipt': 'evidence/binding-receipts/rough-vector-origin.json',
    'historical_kernel_replayed_this_turn': False})

for donor, name in [(C5, 'LogPrimeBoxMesh'), (C6, 'P5OriginalWPhysicalAtomFamilyW')]:
    file = donor / 'resolved-source-object-manifest.json'
    data = json.loads(file.read_text())
    row, = [r for r in data if r['module'] == 'ImbalancedChen.' + name]
    dest = 'c5-log-prime-bindings.json' if donor == C5 else 'c6-current-bindings.json'
    shutil.copyfile(file, EVIDENCE / 'binding-receipts' / dest)
    specs.append({k: row[k] for k in ['module', 'source_path', 'source_sha256', 'source_git_blob', 'object_sha256']} |
        {'reused': True, 'binding_basis': row['binding_basis'],
         'historical_receipt': 'evidence/binding-receipts/' + dest,
         'historical_kernel_replayed_this_turn': False})

result = json.loads((ROOT / 'replay-result.json').read_text())
assert result['status'] == 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING'
source = ROOT / 'src/ImbalancedChen' / (NAME + '.lean')
specs.insert(0, {'module': 'ImbalancedChen.' + NAME, 'source_path': str(source),
    'source_sha256': result['source_sha256'], 'source_git_blob': blob(source),
    'object_sha256': result['olean_sha256'], 'reused': False,
    'binding_basis': 'This exact C7 source strictly compiled and independently kernel checked in task a81c2f48534c4bebb4fd6c4b7656dbb5.'})

env = {**os.environ, 'LEAN_PATH': (ROOT / 'lean-path.txt').read_text().strip()}
command = ['/opt/lean/bin/lean', '--deps', 'ResolveWUniformRankMeshImports.lean']
start = time.time()
resolved = subprocess.run(command, cwd=ROOT / 'src', env=env, text=True,
    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
log = EVIDENCE / 'named-resolution.log'
log.write_text(resolved.stdout)
write(EVIDENCE / 'named-resolution-receipt.json', {'command': command, 'exit': resolved.returncode,
    'seconds': time.time() - start, 'log_sha256': sha(log),
    'scope': 'Expanded actual named-supplier resolver; original replay resolution log and receipt preserved.'})
assert resolved.returncode == 0, resolved.stdout
paths = resolved.stdout.splitlines()
objects = []
for row in specs:
    name = row['module'].split('.')[-1]
    found = [Path(p.strip()) for p in paths if p.strip().endswith('/' + name + '.olean')]
    assert len(found) == 1, (name, found)
    obj, src = found[0], Path(row['source_path'])
    assert sha(src) == row['source_sha256'] and blob(src) == row['source_git_blob'], name
    assert sha(obj) == row['object_sha256'], name
    if row['reused']:
        recorded = expected[row['module']]
        row['working_branch_source_sha256'] = recorded['source_sha256']
        row['working_branch_source_git_blob'] = recorded['source_git_blob']
        row['actual_source_equals_working_branch'] = row['source_sha256'] == recorded['source_sha256']
        if not row['actual_source_equals_working_branch']:
            assert name == 'P5ZU1011OriginalSixteenBoxCertificates'
            comparison = json.loads((EVIDENCE / 'box-donor-source-comparison.json').read_text())
            assert row['source_sha256'] == comparison['actual_accepted_source_sha256']
            assert all(x['definition_identical_ignoring_whitespace'] for x in comparison['declarations'])
            row['source_difference_note'] = 'Exact older accepted donor retained. Required original definitions match; no binding to different branch bytes is claimed.'
        snapshot = EVIDENCE / 'bound-sources' / (name + '.lean')
        shutil.copyfile(src, snapshot)
        row['source_snapshot'] = str(snapshot.relative_to(ROOT))
    else:
        assert not obj.is_symlink() and obj.resolve().is_relative_to(ROOT)
    objects.append(row | {'resolver_path': str(obj), 'resolved_path': str(obj.resolve()),
        'object_bytes': obj.stat().st_size, 'current_resolver_hash_matched': True,
        'recompiled_existing': False})
assert len(objects) == 10
write(ROOT / 'resolved-source-object-manifest.json', objects)

edges = [line.split('|') for line in json.loads((ROOT / 'direct-dependency-edges.json').read_text())]
required = []
for source_name, targets in [
    ('selected_W_row_retained_rank_le', ['canonicalSlots_original_upper_gates', 'canonicalSlots_prod',
        'retained_pow_primeFactors_card_le', 'rational_parameters', 'Tplus_eq_sum']),
    ('exists_selected_W_row_uniform_mesh_budget', ['tendsto_logPrimeMeshStep', 'cutoffMin_le_cell', 'rational_parameters']),
    ('exists_actual_outerSigma_uniform_rank_mesh_W', ['selected_W_row_retained_rank_le',
        'exists_selected_W_row_uniform_mesh_budget', 'actual_outerSigma_fixed_rank_mesh_W'])]:
    for target in targets:
        found = [r for r in edges if r[1] == 'value' and r[2] == NS + source_name and r[3].endswith('.' + target)]
        assert len(found) == 1, (source_name, target, found)
        required.append({'source': found[0][2], 'kind': 'value', 'target': found[0][3]})
write(EVIDENCE / 'consumer-edge-check.json', {'status': 'PASS', 'required_value_edges': required,
    'all_direct_edges': len(edges), 'production_transitive_dag_accepted': False,
    'original_formula_closures': 0, 'S1_terminal_closures': 0})
print(json.dumps({'status': 'NAMED_SUPPLIERS_AND_CONSUMER_BINDING_PASS', 'named_objects': len(objects),
    'required_value_edges': len(required), 'existing_modules_recompiled': 0,
    'legacy_accepted_box_source_preserved': True}), flush=True)
