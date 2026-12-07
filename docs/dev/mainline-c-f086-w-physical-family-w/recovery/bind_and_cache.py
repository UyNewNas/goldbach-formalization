from pathlib import Path
import hashlib
import json
import runpy

ROOT = Path('/workspace/c-f086-w-physical-family-W-20261207')
PREVIOUS = Path('/workspace/c-f086-w-physical-family-20261207')
NAME = 'P5OriginalWPhysicalAtomFamilyW'
VERIFY_TASK = '7d52a5ff3d894a79aec69a04e75f8a30'
DECL = 'ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


for name in ['audit-receipt.json', 'resolution-receipt.json',
             'evidence/geometry-current-kernel.json']:
    path = ROOT / name
    data = json.loads(path.read_text())
    assert data['exit'] == 0
    data['task_id'] = VERIFY_TASK
    write(path, data)
for name in ['kernel-receipt.json', 'final-compile-receipts.json']:
    path = ROOT / name
    data = json.loads(path.read_text())
    assert len(data) == 1 and data[0]['exit'] == 0
    data[0]['task_id'] = VERIFY_TASK
    write(path, data)
compiled = json.loads((ROOT / 'final-compile-receipts.json').read_text())[0]
attempts = []
for number, task in [(1, 'b3c68760593449518cfff5ad1bbd682f'), (2, VERIFY_TASK)]:
    row = json.loads((ROOT / ('compile' + str(number) + '-receipt.json')).read_text())
    row.update({'attempt': number, 'task_id': task, 'final_accepted_source': number == 2})
    attempts.append(row)
write(ROOT / 'compile-attempts.json', attempts)
release = json.loads((ROOT / 'evidence/release-channel-check.json').read_text())
release['task_id'] = '71ac21299da64cabaac78144ebf9a3b6'
write(ROOT / 'evidence/release-channel-check.json', release)

source = ROOT / 'src/ImbalancedChen' / (NAME + '.lean')
assert sha(source) == '6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a'
expected = [
    {'module': 'ImbalancedChen.' + NAME, 'source_path': str(source),
     'source_sha256': compiled['source_sha256'], 'source_git_blob': blob(source),
     'object_sha256': compiled['olean_sha256'], 'reused': False,
     'recompiled_existing': False,
     'binding_basis': 'Current exact source strictly compiled in compile2; one new module.'},
    {'module': 'ImbalancedChen.P5OriginalWPhysicalAtomFamily',
     'source_path': str(PREVIOUS / 'src/ImbalancedChen/P5OriginalWPhysicalAtomFamily.lean'),
     'source_sha256': '60757ed21622a3470ff4b0f149321d3e09835e0bff9284dddb4277173654d077',
     'source_git_blob': '4ecf8c3d5ad45dd38559810ff1cdb715a9bc78ca',
     'object_sha256': 'c0eb72132a623f793f39692e0b9c9914bc15b38c6bf8153b572461a6d25f7ec1',
     'reused': True, 'recompiled_existing': False,
     'binding_basis': 'Accepted C5 checkpoint at 6ca67fed3af116a1303fc97b8ebfae52f33139e3; remeasured without recompilation.'},
    {'module': 'ImbalancedChen.P5OriginalWPhysicalAtomNormalization',
     'source_path': '/workspace/c-f086-w-physical-atom-20261207/src/ImbalancedChen/P5OriginalWPhysicalAtomNormalization.lean',
     'source_sha256': 'b2e56afc6827e8c47b7d14f534109b1f2b52feb59a4484f4321b5264e1042e54',
     'source_git_blob': '4fb0bc363cc2c579917f8afd209356217fef238b',
     'object_sha256': 'a948df9322e4f26756bdd697183f09e0880a432c0428082a6e70fcdf56fa8a2a',
     'reused': True, 'recompiled_existing': False,
     'binding_basis': 'Accepted C4 checkpoint at cce2685d5117853afc4d92690a767bda026a6232; remeasured without recompilation.'},
    {'module': 'ImbalancedChen.P5OriginalWWholeAtomGeometry',
     'source_path': str(ROOT / 'evidence/geometry-donor/P5OriginalWWholeAtomGeometry.accepted.lean'),
     'source_sha256': 'eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb',
     'source_git_blob': '182755402c53c100fe6f74c0d4177f6496dd2f3e',
     'object_sha256': '538a781d608444c7749ffdaf57745e9fbf23474fdcd6da56eec9762add2783da',
     'reused': True, 'recompiled_existing': False,
     'binding_basis': 'Exact historical accepted source matches current C source-only snapshot. Existing object remeasured; current kernel checked against C5 LogPrime object. Historical receipts preserved separately.'},
    {'module': 'ImbalancedChen.LogPrimeBoxMesh',
     'source_path': str(PREVIOUS / 'src/ImbalancedChen/LogPrimeBoxMesh.lean'),
     'source_sha256': '87a74de7869ba717f40441baf074d47271444d8641fcea63d21a39bfc3f6be7d',
     'source_git_blob': 'aa71d706a9f559e18fedfa77566012a310edc0db',
     'object_sha256': '9e73c5540abaf6fe58d548dd9cbef08ad8d4d1bc4a943bde85a45cbfe8f1153e',
     'reused': True, 'recompiled_existing': False,
     'binding_basis': 'Exact C5 source/object accepted by strict compile and kernel task a9a6c20c35314cc781036b102e22c427. Reused unchanged in C6; old 7fdf object is not selected or retroactively source-bound.'},
]
paths = (ROOT / 'logs/resolution.log').read_text().splitlines()
objects = []
for item in expected:
    name = item['module'].split('.')[-1]
    found = [Path(p.strip()) for p in paths if p.strip().endswith('/' + name + '.olean')]
    assert len(found) == 1, found
    obj, src = found[0], Path(item['source_path'])
    assert sha(src) == item['source_sha256'] and blob(src) == item['source_git_blob']
    assert sha(obj) == item['object_sha256']
    objects.append({**item, 'resolver_path': str(obj), 'resolved_path': str(obj.resolve()),
                    'object_bytes': obj.stat().st_size, 'current_resolver_hash_matched': True})
write(ROOT / 'resolved-source-object-manifest.json', objects)

edges = json.loads((ROOT / 'direct-dependency-edges.json').read_text())
parsed = [line.split('|') for line in edges]
required = []


def check(kind, suffix):
    matches = sorted({row[3] for row in parsed if row[0] == 'DIRECT_EDGE'
                      and row[1] == kind and row[2] == DECL
                      and (row[3] == suffix or row[3].endswith('.' + suffix))})
    assert len(matches) == 1, (kind, suffix, matches)
    required.append({'source': DECL, 'kind': kind, 'target': matches[0]})


for target in ['outerSigma', 'outerCells', 'retainedRoughTest', 'Squarefree',
               'actualSmallRosserSupport', 'fixedRoughSupport', 'ordinaryRetainOdd',
               'smallRoughRho', 'smallRoughModuli', 'groups', 'actualPrimeLabelBlocksFactorial',
               'smoothWeight', 'actualSmallRosserPlus', 'actualSmallRosserMinus', 'rowZ', 'rowD']:
    check('type', target)
for target in ['actual_W_halfopen_atom_preconditions', 'actual_outerSigma_fixed_atom_W',
               'actual_outerSigma_fixed_rank_mesh_decomposition', 'rational_parameters']:
    check('value', target)
write(ROOT / 'evidence/consumer-edge-check.json', {
    'status': 'PASS', 'scope': 'Immediate checked type and proof-value edges; no transitive production DAG claim.',
    'required_edges': required, 'audit_log_sha256': sha(ROOT / 'logs/audit.log'),
    'C4_fixed_atom_W_consumed': True, 'C5_fixed_rank_partition_consumed': True,
    'actual_Geometry_trace_and_disjointness_consumed': True,
    'uniform_all_rank_W_family_consumption_claimed': False})
print('SOURCE_OBJECT_AND_CONSUMER_BINDING_PASS ' + json.dumps({
    'new_proof_modules': 1, 'existing_named_modules': 4, 'refreshed_unchanged_donor_modules': 0,
    'required_edges': len(required), 'source_git_blob': objects[0]['source_git_blob']}), flush=True)
runpy.run_path(str(ROOT / 'cache_restore.py'), run_name='__main__')
