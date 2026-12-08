"""Bind the one new object and reuse the ten accepted C7 named bindings.

This records a finite audited supplier subset, not a full production DAG.
No proof or historical dependency is recompiled by this script.
"""
from pathlib import Path
import hashlib
import json
import shutil

ROOT = Path('/workspace/c-f086-w-all-rank-mesh-20261208')
PREVIOUS = Path('/workspace/c-f086-w-uniform-rank-mesh-20261208')
NAME = 'P5OriginalWAllRankMesh'
MODULE = 'ImbalancedChen.' + NAME
DECL = 'ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W'
BASE = '93160e383ea16a4a8cfe5bfdf74c8d9a1e71fe29'
EXPECTED_SOURCE = '161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328'
EXPECTED_OBJECT = '85949530dbe1a6a0f726481a43987ded156a1e1352e5dbaa124bc902e43ce2d8'
EXPECTED_ILEAN = '082c514d9e0a4f323cc40e9d22af830ee9e40d3bec03381fb247e0260ce971f6'
PREVIOUS_BINDINGS = 'e3991da3355a231b72d13b2da8514f5b8757f3d7c875b90b9201948b0813d352'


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
assert result['olean_sha256'] == EXPECTED_OBJECT
assert result['ilean_sha256'] == EXPECTED_ILEAN
assert result['prior_modules_recompiled'] == 0
receipts = json.loads((ROOT / 'replay-receipts.json').read_text())
assert len(receipts) == 4
assert {r['gate'] for r in receipts} == {'compile', 'audit', 'resolution', 'kernel'}
for receipt in receipts:
    assert receipt['exit'] == 0
    assert receipt['log_sha256'] == sha(ROOT / 'logs' / (receipt['gate'] + '.log'))

old_path = PREVIOUS / 'resolved-source-object-manifest.json'
assert sha(old_path) == PREVIOUS_BINDINGS
old_rows = json.loads(old_path.read_text())
assert len(old_rows) == 10
assert MODULE not in {r['module'] for r in old_rows}
evidence = ROOT / 'evidence'
evidence.mkdir(exist_ok=True)
for filename, target in [
    ('resolved-source-object-manifest.json', 'prior-c7-bindings.json'),
    ('replay-result.json', 'prior-c7-replay-result.json'),
    ('replay-receipts.json', 'prior-c7-replay-receipts.json'),
    ('restore-acceptance.json', 'prior-c7-restore-acceptance.json'),
    ('archive-metadata.json', 'prior-c7-archive-metadata.json'),
]:
    shutil.copyfile(PREVIOUS / filename, evidence / target)
shutil.copyfile(PREVIOUS / 'src/ImbalancedChen/P5OriginalWUniformRankMesh.lean',
                evidence / 'P5OriginalWUniformRankMesh.lean')

resolution = (ROOT / 'logs/resolution.log').read_text().splitlines()
rows = []
source = ROOT / 'src/ImbalancedChen' / (NAME + '.lean')
assert sha(source) == EXPECTED_SOURCE
current = {
    'module': MODULE,
    'source_path': str(source),
    'source_sha256': EXPECTED_SOURCE,
    'source_git_blob': blob(source),
    'object_sha256': EXPECTED_OBJECT,
    'reused': False,
    'binding_basis': 'Exact source strict/audit/kernel PASS in task 4b5709d10b0e4c7a9bd10dbc421b3649.',
}
for item in [current] + old_rows:
    name = item['module'].split('.')[-1]
    matching = [Path(p.strip()) for p in resolution
                if p.strip().endswith('/' + name + '.olean')]
    assert len(matching) == 1, (name, matching)
    obj = matching[0]
    assert sha(obj) == item['object_sha256'], name
    src = Path(item['source_path'])
    assert sha(src) == item['source_sha256'], name
    assert blob(src) == item['source_git_blob'], name
    if name == NAME:
        assert not obj.is_symlink()
        assert obj.resolve().is_relative_to(ROOT)
        assert sha(obj.with_suffix('.ilean')) == EXPECTED_ILEAN
        row = dict(item)
    else:
        assert obj.is_symlink()
        row = {k: item[k] for k in [
            'module', 'source_path', 'source_sha256', 'source_git_blob', 'object_sha256']}
        row.update({
            'reused': True,
            'binding_basis': 'REUSED_ACCEPTED: exact prior C7 named-source/object binding; current resolver bytes remeasured.',
            'prior_binding_manifest': 'evidence/prior-c7-bindings.json',
            'prior_binding_manifest_sha256': PREVIOUS_BINDINGS,
            'prior_binding_commit': BASE,
            'prior_binding_entry_module': item['module'],
            'historical_kernel_replayed_this_turn': False,
        })
        for key in ['working_branch_source_sha256', 'working_branch_source_git_blob',
                    'actual_source_equals_working_branch']:
            if key in item:
                row[key] = item[key]
    row.update({'resolver_path': str(obj), 'resolved_path': str(obj.resolve()),
                'object_bytes': obj.stat().st_size, 'current_resolver_hash_matched': True,
                'recompiled_existing': False})
    rows.append(row)
assert len(rows) == 11
write(ROOT / 'resolved-source-object-manifest.json', rows)

edges = json.loads((ROOT / 'direct-dependency-edges.json').read_text())
assert len(edges) == 303
required = [
    'ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_actual_outerSigma_uniform_rank_mesh_W',
    'Finset.sum_fiberwise_of_maps_to',
    'Finset.sum_comm',
]
for name in required:
    assert 'DIRECT_EDGE|value|' + DECL + '|' + name in edges
counts = {kind: sum(e.startswith('DIRECT_EDGE|' + kind + '|') for e in edges)
          for kind in ['type', 'value']}
report = {
    'status': 'PASS',
    'base_commit': BASE,
    'new_module': MODULE,
    'new_decl': DECL,
    'source_sha256': EXPECTED_SOURCE,
    'source_git_blob': blob(source),
    'olean_sha256': EXPECTED_OBJECT,
    'ilean_sha256': EXPECTED_ILEAN,
    'named_modules_bound': len(rows),
    'new_modules_compiled': 1,
    'old_modules_recompiled': 0,
    'old_module_kernel_replay_this_turn': False,
    'direct_edges': len(edges),
    'direct_edges_by_kind': counts,
    'required_actual_value_edges': required,
    'full_production_transitive_dag_accepted': False,
    'box_certificate_note': 'The exact historical d9015557 donor source remains authoritative for its object; the different working-branch c2ababe source is not rebound to it.',
}
write(evidence / 'binding-report.json', report)
print('NAMED_SOURCE_OBJECT_BINDING_PASS ' + json.dumps(report), flush=True)
