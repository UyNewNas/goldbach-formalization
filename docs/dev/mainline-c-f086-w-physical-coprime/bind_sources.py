"""Reuse the C11 finite provenance set and bind the one new coprimality object.

The two preexisting runtime-only source-provenance limits are retained.
No old module is recompiled and no complete production DAG is claimed.
"""
from pathlib import Path
import hashlib
import json
import shutil

ROOT = Path('/workspace/c-f086-w-physical-coprime-20261208')
PREVIOUS = Path('/workspace/c-f086-w-physical-support-20261208-v2')
NAME = 'P5OriginalWPhysicalCoprime'
MODULE = 'ImbalancedChen.' + NAME
BASE = 'b546129051bd678c07405b962ed304dfad89c4c7'
SOURCE_BINDINGS = '1eaf9f2477537505d8c4b76db55c7fb00d639ec2d31e2001df0d9194af73b407'
RUNTIME_BINDINGS = 'e8b9565a64a6128f906a659c24076e52b57a15e9bdd084f4035d31619e41770b'
EXPECTED_SOURCE = '1fb0ac4bb6d31af9a6d20dd8a2febd16fd032737983c70e5e996d1ebaf4c56df'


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
assert result['source_sha256'] == EXPECTED_SOURCE and result['prior_modules_recompiled'] == 0
receipts = json.loads((ROOT / 'replay-receipts.json').read_text())
assert len(receipts) == 4 and {r['gate'] for r in receipts} == {'compile', 'audit', 'resolution', 'kernel'}
for r in receipts:
    assert r['exit'] == 0 and r['log_sha256'] == sha(ROOT / 'logs' / (r['gate'] + '.log'))

evidence = ROOT / 'evidence'
evidence.mkdir(exist_ok=True)
old_source_path = PREVIOUS / 'resolved-source-object-manifest.json'
old_runtime_path = PREVIOUS / 'resolved-runtime-object-manifest.json'
assert sha(old_source_path) == SOURCE_BINDINGS and sha(old_runtime_path) == RUNTIME_BINDINGS
old_sources = json.loads(old_source_path.read_text())
old_runtime = json.loads(old_runtime_path.read_text())
assert len(old_sources) == 21 and len(old_runtime) == 23
assert json.loads((PREVIOUS / 'restore-acceptance.json').read_text())['status'] == 'PASS'
for filename, target in [
    ('resolved-source-object-manifest.json', 'prior-c11-source-bindings.json'),
    ('resolved-runtime-object-manifest.json', 'prior-c11-runtime-bindings.json'),
    ('replay-result.json', 'prior-c11-replay-result.json'),
    ('replay-receipts.json', 'prior-c11-replay-receipts.json'),
    ('restore-acceptance.json', 'prior-c11-restore-acceptance.json'),
    ('archive-metadata.json', 'prior-c11-archive-metadata.json'),
]:
    shutil.copyfile(PREVIOUS / filename, evidence / target)
shutil.copyfile(PREVIOUS / 'src/ImbalancedChen/P5OriginalWPhysicalSupport.lean',
                evidence / 'P5OriginalWPhysicalSupport.lean')

resolution = (ROOT / 'logs/resolution.log').read_text().splitlines()
def resolved(name):
    paths = [Path(p.strip()) for p in resolution if p.strip().endswith('/' + name + '.olean')]
    assert len(paths) == 1, (name, paths)
    return paths[0]

new_source = ROOT / 'src/ImbalancedChen' / (NAME + '.lean')
new_object = resolved(NAME)
assert not new_object.is_symlink() and new_object.resolve().is_relative_to(ROOT)
assert sha(new_source) == EXPECTED_SOURCE
assert sha(new_object) == result['olean_sha256']
assert sha(new_object.with_suffix('.ilean')) == result['ilean_sha256']
new = {'module': MODULE, 'source_path': str(new_source), 'source_sha256': EXPECTED_SOURCE,
    'source_git_blob': blob(new_source), 'object_sha256': result['olean_sha256'],
    'reused': False, 'source_object_binding': True, 'resolver_path': str(new_object),
    'resolved_path': str(new_object.resolve()), 'object_bytes': new_object.stat().st_size,
    'current_resolver_hash_matched': True, 'recompiled_existing': False,
    'binding_basis': 'Exact source strict compile, actual declaration audit, resolution and independent kernel PASS in task 8b45c69cb6134eb59197c551a1b67107; no source changes after strict PASS.'}
rows = [new]
for old in old_sources:
    name = old['module'].split('.')[-1]
    source, obj = Path(old['source_path']), resolved(name)
    assert sha(source) == old['source_sha256'] and blob(source) == old['source_git_blob']
    assert sha(obj) == old['object_sha256'] and obj.is_symlink()
    inherited = PREVIOUS / 'lib/ImbalancedChen' / (name + '.olean')
    assert sha(inherited) == old['object_sha256']
    row = {k: old[k] for k in ['module', 'source_path', 'source_sha256', 'source_git_blob', 'object_sha256']}
    row.update(reused=True, source_object_binding=True,
        binding_basis='Exact accepted C11 finite named source/object binding; current source and resolved object bytes remeasured.',
        prior_binding_manifest='evidence/prior-c11-source-bindings.json',
        prior_binding_manifest_sha256=SOURCE_BINDINGS, prior_binding_commit=BASE,
        resolver_path=str(obj), resolved_path=str(obj.resolve()), object_bytes=obj.stat().st_size,
        current_resolver_hash_matched=True, inherited_c11_object_hash_matched=True,
        recompiled_existing=False, historical_kernel_replayed_this_turn=False)
    for k in ['working_branch_source_sha256', 'working_branch_source_git_blob', 'actual_source_equals_working_branch']:
        if k in old:
            row[k] = old[k]
    rows.append(row)
assert len(rows) == 22 and len({r['module'] for r in rows}) == 22
write(ROOT / 'resolved-source-object-manifest.json', rows)

runtime = list(rows)
unbound = [r for r in old_runtime if not r['source_object_binding']]
assert {r['module'] for r in unbound} == {'ImbalancedChen.ActualSmallRosser', 'ImbalancedChen.SmallRoughAttachment'}
for old in unbound:
    name = old['module'].split('.')[-1]
    obj = resolved(name)
    assert obj.is_symlink() and sha(obj) == old['object_sha256']
    assert sha(PREVIOUS / 'lib/ImbalancedChen' / (name + '.olean')) == old['object_sha256']
    row = dict(old)
    row.update(resolver_path=str(obj), resolved_path=str(obj.resolve()), object_bytes=obj.stat().st_size,
        current_resolver_hash_matched=True, inherited_c11_object_hash_matched=True,
        source_object_binding=False, recompiled_existing=False,
        prior_runtime_manifest='evidence/prior-c11-runtime-bindings.json',
        prior_runtime_manifest_sha256=RUNTIME_BINDINGS, prior_binding_commit=BASE,
        binding_basis='Exact inherited C11 runtime object and its historical-use evidence; no historical compile-source binding is asserted.')
    target = ROOT / row['historical_use_evidence']
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(PREVIOUS / row['historical_use_evidence'], target)
    runtime.append(row)
assert len(runtime) == 24 and len({r['module'] for r in runtime}) == 24
write(ROOT / 'resolved-runtime-object-manifest.json', runtime)
edges = json.loads((ROOT / 'direct-dependency-edges.json').read_text())
report = {'status': 'PASS_WITH_EXPLICIT_INHERITED_SOURCE_PROVENANCE_LIMIT', 'base_commit': BASE,
    'new_module': MODULE, 'new_public_declarations': 1, 'new_private_helpers': 2,
    'source_sha256': EXPECTED_SOURCE, 'source_git_blob': blob(new_source),
    'olean_sha256': result['olean_sha256'], 'ilean_sha256': result['ilean_sha256'],
    'named_source_object_pairs_bound': len(rows), 'named_runtime_objects_checked': len(runtime),
    'runtime_only_donors': [r['module'] for r in unbound],
    'new_modules_compiled': 1, 'old_modules_recompiled': 0, 'direct_edges': len(edges),
    'direct_edges_by_kind': {k: sum(e.startswith('DIRECT_EDGE|' + k + '|') for e in edges) for k in ['type', 'value']},
    'actual_original_coefficient_identity_checked': True, 'full_production_transitive_dag_accepted': False,
    'historical_sources': 'The inherited C11 finite source bindings and two runtime-only provenance limits are preserved; no current working source is retroactively assigned to old objects.',
    'mathematical_axiom_or_external_input_added': False}
write(evidence / 'binding-report.json', report)
print('FINITE_BINDING_AUDIT_PASS ' + json.dumps(report), flush=True)
