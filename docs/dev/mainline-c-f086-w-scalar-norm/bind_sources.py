"""Bind the scalar-norm object and the finite set of actual reused suppliers.

This checks the inherited C8 manifest and the actual historical run/finish
sources. It neither rebuilds old modules nor claims a complete production DAG.
"""
from pathlib import Path
import gzip
import hashlib
import json
import shutil
import tarfile

ROOT = Path('/workspace/c-f086-w-scalar-norm-20261208-v2')
PREVIOUS = Path('/workspace/c-f086-w-all-rank-mesh-20261208')
LINE_B = Path('/workspace/line-b-w627-20261206')
NAME = 'P5OriginalWScalarNorm'
MODULE = 'ImbalancedChen.' + NAME
BASE = '360396d9dbad94a75fc324829b38d41ef1ca410f'
PREVIOUS_BINDINGS = 'c7e1ea94911ecb0aef733174eafeee9ce1592493c76d42350c0c1a021acc4707'
EXPECTED_SOURCE = '8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


result = json.loads((ROOT / 'replay-result.json').read_text())
assert result['status'] == 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING'
assert result['source_sha256'] == EXPECTED_SOURCE
assert result['prior_modules_recompiled'] == 0
receipts = json.loads((ROOT / 'replay-receipts.json').read_text())
assert len(receipts) == 4
assert {r['gate'] for r in receipts} == {'compile', 'audit', 'resolution', 'kernel'}
for r in receipts:
    assert r['exit'] == 0 and r['log_sha256'] == sha(ROOT / 'logs' / (r['gate'] + '.log'))

evidence = ROOT / 'evidence'
evidence.mkdir(exist_ok=True)
old_manifest = PREVIOUS / 'resolved-source-object-manifest.json'
assert sha(old_manifest) == PREVIOUS_BINDINGS
old_rows = json.loads(old_manifest.read_text())
assert len(old_rows) == 11
for filename, target in [
    ('resolved-source-object-manifest.json', 'prior-c8-bindings.json'),
    ('replay-result.json', 'prior-c8-replay-result.json'),
    ('replay-receipts.json', 'prior-c8-replay-receipts.json'),
    ('restore-acceptance.json', 'prior-c8-restore-acceptance.json'),
    ('archive-metadata.json', 'prior-c8-archive-metadata.json'),
]:
    shutil.copyfile(PREVIOUS / filename, evidence / target)
shutil.copyfile(PREVIOUS / 'src/ImbalancedChen/P5OriginalWAllRankMesh.lean',
                evidence / 'P5OriginalWAllRankMesh.lean')

items = [{
    'module': MODULE, 'source_path': str(ROOT / 'src/ImbalancedChen' / (NAME + '.lean')),
    'source_sha256': EXPECTED_SOURCE,
    'object_sha256': result['olean_sha256'], 'reused': False,
    'binding_basis': 'Exact source strict compile in task 22cf3347d2874c3badd504a540f646c7; corrected audit plus resolution and independent kernel acceptance in task 4a8510e8388b438f9372d75546cfe65f. Proof bytes unchanged after strict PASS.',
}]
for old in old_rows:
    row = {k: old[k] for k in ['module', 'source_path', 'source_sha256', 'source_git_blob', 'object_sha256']}
    row.update(reused=True, binding_basis='Exact previously accepted C8 named source/object binding; current resolver bytes remeasured.',
               prior_binding_manifest='evidence/prior-c8-bindings.json',
               prior_binding_manifest_sha256=PREVIOUS_BINDINGS,
               prior_binding_commit=BASE, historical_kernel_replayed_this_turn=False)
    for k in ['working_branch_source_sha256', 'working_branch_source_git_blob', 'actual_source_equals_working_branch']:
        if k in old:
            row[k] = old[k]
    items.append(row)

for directory, name, archive_name, expected_archive in [
    ('c-f086-w-whole-atom-20261207', 'P5OriginalWWholeAtomGroups',
     'f086-w-whole-atom-groups-20261207.tar.gz', 'bdd88416b658c9fe9cdbc08e98162da6de14c5be4091e1d79edbd9ad39bd0404'),
    ('c-f086-w-normalized-20261207', 'P5OriginalWWholeAtomNormalized',
     'f086-w16-normalized-regroup-20261207.tar.gz', '61afd633b014ac96185be47c26e0b55e475650b5fe2ef4b1a3d51beefddb7131'),
]:
    donor = Path('/workspace') / directory
    archive = donor / archive_name
    assert sha(archive) == expected_archive
    source = donor / 'src/ImbalancedChen' / (name + '.lean')
    obj = donor / 'lib/ImbalancedChen' / (name + '.olean')
    members = []
    with tarfile.open(archive) as tar:
        for member in tar.getmembers():
            if not member.isfile():
                continue
            data = tar.extractfile(member).read()
            digest = hashlib.sha256(data).hexdigest()
            members.append({'name': member.name, 'bytes': len(data), 'sha256': digest})
            if member.name == './src/ImbalancedChen/' + name + '.lean':
                assert data == source.read_bytes()
            if member.name == './lib/ImbalancedChen/' + name + '.olean':
                assert data == obj.read_bytes()
            if member.name.endswith(('.log', '.lean')) or member.name == './SHA256SUMS':
                target = evidence / 'historical' / name / member.name.removeprefix('./')
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
    write(evidence / 'historical' / name / 'archive-binding.json', {
        'archive': str(archive), 'archive_sha256': expected_archive, 'members': members,
        'source_and_object_match_actual_archive': True, 'historical_kernel_replayed_this_turn': False})
    items.append({'module': 'ImbalancedChen.' + name, 'source_path': str(source),
        'source_sha256': sha(source), 'object_sha256': sha(obj), 'reused': True,
        'binding_basis': 'Actual historical archive contains the exact source/object pair and original audit/kernel logs; current pair remeasured.',
        'archive_sha256': expected_archive, 'historical_kernel_replayed_this_turn': False})

origins_path = LINE_B / 'new-object-source-origins.json.gz'
origins = json.loads(gzip.decompress(origins_path.read_bytes()))
hits = []
def walk(value):
    if isinstance(value, dict):
        if value.get('object_sha256') == '87ae294959113e039d9bb855d27915c76d77f1e0e89474fc6f4dfa52746657d7':
            hits.append(value)
        else:
            for child in value.values():
                walk(child)
    elif isinstance(value, list):
        for child in value:
            walk(child)
walk(origins)
assert len(hits) == 1 and hits[0]['compile_exit'] == 0
run_origin = hits[0]
run_source = LINE_B / 'src/ImbalancedChen/Part3ActualWThreeCapacityRun.lean'
assert sha(run_source) == run_origin['source_sha256'] == 'bf04ebca20b7e8769d0e1765b37ea996df4d464f7f23f92823827f88b7930469'
assert blob(run_source) == run_origin['source_origin']['git_blob']
write(evidence / 'historical/run-origin.json', {'origin_manifest_sha256': sha(origins_path), 'entry': run_origin})
items.append({'module': 'ImbalancedChen.Part3ActualWThreeCapacityRun', 'source_path': str(run_source),
    'source_sha256': sha(run_source), 'object_sha256': run_origin['object_sha256'], 'reused': True,
    'binding_basis': 'Exact accepted line-B source/object origin entry with compile_exit 0; historical source blob and current resolver bytes remeasured.',
    'historical_kernel_replayed_this_turn': False})

completion_receipts = LINE_B / 'logs/round-1602/w-residual/final-receipts.json'
cr = json.loads(completion_receipts.read_text())
assert len(cr) == 3 and {r['stage'] for r in cr} == {'strict', 'audit', 'kernel'}
completion_source = LINE_B / 'src/ImbalancedChen/Part3ActualWResidualCompletion.lean'
for r in cr:
    assert r['exit'] == 0
    assert r['source_sha256'] == sha(completion_source) == 'c788dec7025b3d5a3d45a1a9f5ff80af8423ddfa8d1978dcd53bd6d30196eca8'
    assert r['object_sha256'] == '925975ad0a19b7d86acef9b82d35d11074354dce9e8ef2d422ac24cd07885ddc'
    log = LINE_B / r['log']
    assert sha(log) == r['log_sha256']
    shutil.copyfile(log, evidence / ('historical/completion-' + r['stage'] + '.log'))
shutil.copyfile(completion_receipts, evidence / 'historical/completion-receipts.json')
items.append({'module': 'ImbalancedChen.Part3ActualWResidualCompletion', 'source_path': str(completion_source),
    'source_sha256': sha(completion_source), 'object_sha256': cr[0]['object_sha256'], 'reused': True,
    'binding_basis': 'Exact source/object pair in historical round-1602 strict/audit/kernel receipts, all exit 0; current bytes remeasured.',
    'historical_kernel_replayed_this_turn': False})
for source in [run_source, completion_source]:
    shutil.copyfile(source, evidence / 'historical' / source.name)

resolution = (ROOT / 'logs/resolution.log').read_text().splitlines()
rows = []
for item in items:
    name = item['module'].split('.')[-1]
    matches = [Path(p.strip()) for p in resolution if p.strip().endswith('/' + name + '.olean')]
    assert len(matches) == 1, (name, matches)
    obj = matches[0]
    source = Path(item['source_path'])
    assert sha(obj) == item['object_sha256'] and sha(source) == item['source_sha256'], name
    if 'source_git_blob' in item:
        assert blob(source) == item['source_git_blob'], name
    assert obj.is_symlink() == item['reused'], name
    if not item['reused']:
        assert obj.resolve().is_relative_to(ROOT)
        assert sha(obj.with_suffix('.ilean')) == result['ilean_sha256']
    item.update(source_git_blob=blob(source), resolver_path=str(obj), resolved_path=str(obj.resolve()),
                object_bytes=obj.stat().st_size, current_resolver_hash_matched=True, recompiled_existing=False)
    if name in ['Part3ActualWResidualCompletion', 'Part3ActualWThreeCapacityRun']:
        working = Path('/workspace/goldbach-line-c/ImbalancedChen') / (name + '.lean')
        item.update(working_branch_source_sha256=sha(working), working_branch_source_git_blob=blob(working),
                    actual_source_equals_working_branch=sha(source) == sha(working))
    rows.append(item)
assert len(rows) == 16 and len({r['module'] for r in rows}) == 16
write(ROOT / 'resolved-source-object-manifest.json', rows)
edges = json.loads((ROOT / 'direct-dependency-edges.json').read_text())
ns = 'ImbalancedChen.P5Z.OriginalWScalarNorm.'
private = '_private.ImbalancedChen.P5OriginalWScalarNorm.0.' + ns
assert 'DIRECT_EDGE|type|' + private + 'actual_W_scalar_abs_le|ImbalancedChen.P5Z.OriginalWWholeAtomGroups.groups' in edges
report = {'status': 'PASS', 'base_commit': BASE, 'new_module': MODULE,
    'new_public_declarations': 1, 'new_private_helpers': 5,
    'source_sha256': EXPECTED_SOURCE, 'source_git_blob': blob(ROOT / 'src/ImbalancedChen' / (NAME + '.lean')),
    'olean_sha256': result['olean_sha256'], 'ilean_sha256': result['ilean_sha256'],
    'named_modules_bound': len(rows), 'new_modules_compiled': 1, 'old_modules_recompiled': 0,
    'direct_edges': len(edges), 'direct_edges_by_kind': {k: sum(e.startswith('DIRECT_EDGE|' + k + '|') for e in edges) for k in ['type', 'value']},
    'actual_original_groups_identity_checked': True, 'full_production_transitive_dag_accepted': False,
    'historical_sources': 'Use actual historical run, residual-completion and box-certificate source bytes; different working-tree sources are not rebound to old objects.'}
write(evidence / 'binding-report.json', report)
print('NAMED_SOURCE_OBJECT_BINDING_PASS ' + json.dumps(report), flush=True)
