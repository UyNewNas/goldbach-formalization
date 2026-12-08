"""Bind the finite named supplier set without rebuilding the inherited DAG.

Twenty-one source/object pairs are backed by actual accepted compile/archive
records. Two additional inherited C10 objects have runtime and historical-use
evidence only; this script deliberately does not invent their source bindings.
"""
from pathlib import Path
import hashlib
import json
import shutil
import tarfile
import zipfile

ROOT = Path('/workspace/c-f086-w-physical-support-20261208-v2')
PREVIOUS = Path('/workspace/c-f086-w-scalar-norm-20261208-v2')
LINE_B = Path('/workspace/line-b-w627-20261206')
NAME = 'P5OriginalWPhysicalSupport'
MODULE = 'ImbalancedChen.' + NAME
BASE = 'b7044b14ba9b7fbe6bfa2d576e5142aa10b3bb4a'
PREVIOUS_BINDINGS = '478c3ea63a11d0d51bf8158b36f80a29fd51b185500157f5dabeec6784a76519'
EXPECTED_SOURCE = '4cc23ce85017d7e9135ac70803276140316df21d08350385311b80d37fdddb63'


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
old_manifest = PREVIOUS / 'resolved-source-object-manifest.json'
assert sha(old_manifest) == PREVIOUS_BINDINGS
old_rows = json.loads(old_manifest.read_text())
assert len(old_rows) == 16
for filename, target in [
    ('resolved-source-object-manifest.json', 'prior-c10-bindings.json'),
    ('replay-result.json', 'prior-c10-replay-result.json'),
    ('replay-receipts.json', 'prior-c10-replay-receipts.json'),
    ('restore-acceptance.json', 'prior-c10-restore-acceptance.json'),
    ('archive-metadata.json', 'prior-c10-archive-metadata.json'),
]:
    shutil.copyfile(PREVIOUS / filename, evidence / target)
shutil.copyfile(PREVIOUS / 'src/ImbalancedChen/P5OriginalWScalarNorm.lean',
                evidence / 'P5OriginalWScalarNorm.lean')

items = [{
    'module': MODULE, 'source_path': str(ROOT / 'src/ImbalancedChen' / (NAME + '.lean')),
    'source_sha256': EXPECTED_SOURCE, 'object_sha256': result['olean_sha256'], 'reused': False,
    'binding_basis': 'Exact source strict compile, actual declaration audit, resolution and independent kernel PASS in task f9216e99a4a14082aad68646babc3ae7; no source changes after strict PASS.',
}]
for old in old_rows:
    row = {k: old[k] for k in ['module', 'source_path', 'source_sha256', 'source_git_blob', 'object_sha256']}
    row.update(reused=True, binding_basis='Exact previously accepted C10 named source/object binding; current resolver bytes remeasured.',
               prior_binding_manifest='evidence/prior-c10-bindings.json',
               prior_binding_manifest_sha256=PREVIOUS_BINDINGS,
               prior_binding_commit=BASE, historical_kernel_replayed_this_turn=False)
    for k in ['working_branch_source_sha256', 'working_branch_source_git_blob', 'actual_source_equals_working_branch']:
        if k in old:
            row[k] = old[k]
    items.append(row)

for directory, name, archive_name, expected_archive, expected_source, expected_object in [
    ('c-f086-w-medium-20261207', 'P5OriginalWWholeAtomMediumGates',
     'f086-w16-whole-atom-medium-20261207.tar.gz', '4c06e7724d526fd8b58efe8580ae66f06d41f6a0a37e7c0c1fadf1419c6f23bc',
     '56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2',
     '0ea6b3a7eb0b264c9290b8afa739e24d83cef057a7bfbfc5a099514308cb3add'),
    ('c-f086-whole-atom-20261207.hFbv8P', 'P5SelectedRealWholeAtomGroups',
     'f086-selected-whole-atom-20261207.tar.gz', '15b4bb0e6b324403c52f6bd9d2815af5f8534c15d841ff2b8a36a3d23487a64f',
     '1927cbd76c50da8c82ed210fcaf7dfcae7b66218f713e9eaa65c2a6331ae81f2',
     '74d3bd918a42a262a5c99924cb733d18bef940ce8b2e2a683711e15fe7c4a850'),
]:
    donor = Path('/workspace') / directory
    archive = donor / archive_name
    assert sha(archive) == expected_archive
    source = donor / 'src/ImbalancedChen' / (name + '.lean')
    obj = donor / 'lib/ImbalancedChen' / (name + '.olean')
    assert sha(source) == expected_source and sha(obj) == expected_object
    members, seen = [], set()
    with tarfile.open(archive) as tar:
        for member in tar.getmembers():
            if not member.isfile():
                continue
            data = tar.extractfile(member).read()
            digest = hashlib.sha256(data).hexdigest()
            members.append({'name': member.name, 'bytes': len(data), 'sha256': digest})
            rel = member.name.removeprefix('./')
            for kind, path in [('source', source), ('object', obj)]:
                if rel == str(path.relative_to(donor)):
                    assert data == path.read_bytes()
                    seen.add(kind)
            if rel.endswith(('.log', '.lean')) or rel in ['SHA256SUMS', 'receipt.json']:
                target = evidence / 'historical' / name / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
    assert seen == {'source', 'object'}
    write(evidence / 'historical' / name / 'archive-binding.json', {
        'archive': str(archive), 'archive_sha256': expected_archive, 'members': members,
        'source_and_object_match_actual_archive': True, 'historical_kernel_replayed_this_turn': False})
    items.append({'module': 'ImbalancedChen.' + name, 'source_path': str(source),
        'source_sha256': expected_source, 'object_sha256': expected_object, 'reused': True,
        'binding_basis': 'Actual historical archive contains the exact source/object pair and original audit/kernel records; current pair remeasured.',
        'archive_sha256': expected_archive, 'historical_kernel_replayed_this_turn': False})

donor = Path('/workspace/c-f086-fixedgroup-endpoint-restore-20261207.eEPkCK')
name = 'P5PresievedFineLabelPrimeBoxes'
receipt = json.loads((donor / 'receipt.json').read_text())
row = next(r for r in receipt['modules'] if r['module'] == name)
source = donor / 'src/ImbalancedChen' / (name + '.lean')
obj = donor / 'lib/ImbalancedChen' / (name + '.olean')
assert row['strict'] == row['kernel'] == 'PASS'
assert sha(source) == row['source_sha256'] == '66127301ab77828a1c766d1273b7144db53610101aca5d063cba1a656eb18f32'
assert sha(obj) == row['olean_sha256'] == 'd14accdee11e361651edc49fb13a652f9c3980e6c38100fbb92979bd4c083632'
assert blob(source) == row['compiled_source_blob']
shutil.copyfile(donor / 'receipt.json', evidence / 'historical/fixedgroup-restored-receipt.json')
shutil.copyfile(source, evidence / 'historical' / source.name)
items.append({'module': 'ImbalancedChen.' + name, 'source_path': str(source),
    'source_sha256': sha(source), 'object_sha256': sha(obj), 'reused': True,
    'binding_basis': 'Exact historical fixedgroup isolated-restore receipt identifies source Git blob, source/object SHA and strict/kernel PASS; actual pair remeasured.',
    'historical_receipt_sha256': sha(donor / 'receipt.json'), 'historical_kernel_replayed_this_turn': False})

name = 'ActualFrozenSlotCoefficientRegrouping'
archive = LINE_B / 'b-w627-label-native-recovery-20261206.zip'
with zipfile.ZipFile(archive) as z:
    manifest_path = 'logs/round-next-b/checkpoint-manifest.json'
    historical = json.loads(z.read(manifest_path))
    entry = historical['recovered_modules']['ImbalancedChen.' + name]
    assert entry['source_sha256'] == '8f609edc91cfc6afb1b1129474277c8972518303aed5f5be511b23a78465c42a'
    assert entry['object_sha256'] == 'da23b186060e0a906a8574b79eae5da2f342a7ae7b0cef2b9fe727a5477385a5'
    assert {r['stage'] for r in entry['checks']} == {'compile', 'audit', 'kernel'}
    for key, digest in [('source', entry['source_sha256']), ('object', entry['object_sha256'])]:
        assert hashlib.sha256(z.read(entry[key])).hexdigest() == digest
        assert sha(LINE_B / entry[key]) == digest
    for r in entry['checks']:
        assert r['exit'] == 0 and r['source_sha256'] == entry['source_sha256'] and r['object_sha256'] == entry['object_sha256']
        log = z.read(r['log'])
        assert hashlib.sha256(log).hexdigest() == r['log_sha256']
        (evidence / 'historical' / (name + '.' + r['stage'] + '.log')).write_bytes(log)
    source = LINE_B / entry['source']
    shutil.copyfile(source, evidence / 'historical' / source.name)
    write(evidence / 'historical/frozen-regroup-origin.json', {
        'archive': str(archive), 'archive_sha256': sha(archive), 'manifest_entry': manifest_path,
        'manifest_sha256': hashlib.sha256(z.read(manifest_path)).hexdigest(), 'entry': entry})
items.append({'module': 'ImbalancedChen.' + name, 'source_path': str(source),
    'source_sha256': entry['source_sha256'], 'object_sha256': entry['object_sha256'], 'reused': True,
    'binding_basis': 'Exact line-B round-next-b archive source/object bytes and compile/audit/kernel receipts, all exit 0; current pair remeasured.',
    'archive_sha256': sha(archive), 'historical_kernel_replayed_this_turn': False})

resolution = (ROOT / 'logs/resolution.log').read_text().splitlines()
def resolved(name):
    paths = [Path(p.strip()) for p in resolution if p.strip().endswith('/' + name + '.olean')]
    assert len(paths) == 1, (name, paths)
    return paths[0]

rows = []
for item in items:
    name = item['module'].split('.')[-1]
    obj, source = resolved(name), Path(item['source_path'])
    assert sha(obj) == item['object_sha256'] and sha(source) == item['source_sha256'], name
    if 'source_git_blob' in item:
        assert blob(source) == item['source_git_blob']
    assert obj.is_symlink() == item['reused'], name
    if not item['reused']:
        assert obj.resolve().is_relative_to(ROOT) and sha(obj.with_suffix('.ilean')) == result['ilean_sha256']
    item.update(source_git_blob=blob(source), resolver_path=str(obj), resolved_path=str(obj.resolve()),
                object_bytes=obj.stat().st_size, current_resolver_hash_matched=True,
                recompiled_existing=False, source_object_binding=True)
    rows.append(item)
assert len(rows) == 21 and len({r['module'] for r in rows}) == 21
write(ROOT / 'resolved-source-object-manifest.json', rows)

runtime = list(rows)
for name, digest, archive_name, manifest_name in [
    ('ActualSmallRosser', '8b9d315af1bb29a66a9f2cde7d9fc348a150719752d65d35c26e44eb469ebaec',
     'b-w627-native-completion-recovery-20261206.zip', 'logs/round-w16-completion/checkpoint-manifest.json'),
    ('SmallRoughAttachment', '67ff4aaadecdf9daa6d68985549a075b91b81f615a502c9a2491662f3954bfb9',
     'b-w627-presieved-joint-20261207.zip', 'checkpoint-manifest.json'),
]:
    module = 'ImbalancedChen.' + name
    obj = resolved(name)
    inherited = PREVIOUS / 'lib/ImbalancedChen' / (name + '.olean')
    assert obj.is_symlink() and sha(obj) == sha(inherited) == digest
    archive = LINE_B / archive_name
    with zipfile.ZipFile(archive) as z:
        raw = z.read(manifest_name)
        historical = json.loads(raw)
        if name == 'ActualSmallRosser':
            checks = historical['recovered_modules']['ImbalancedChen.P5ZU1011OriginalW16SmallBetaMonomials']['checks']
            uses = [i for c in checks for i in c['direct_imports'] if i['module'] == module]
            assert uses and all(i['object_sha256'] == digest for i in uses)
        else:
            uses = [{'module': module, 'object_sha256': r['direct_imports'][module]}
                    for r in historical['modules'] if module in r.get('direct_imports', {})]
            assert uses and all(i['object_sha256'] == digest for i in uses)
    proof = {'archive': str(archive), 'archive_sha256': sha(archive),
             'manifest_entry': manifest_name, 'manifest_sha256': hashlib.sha256(raw).hexdigest(),
             'historical_uses': uses, 'source_object_binding': False}
    write(evidence / 'historical' / (name + '.runtime-use.json'), proof)
    runtime.append({'module': module, 'object_sha256': digest, 'reused': True,
        'resolver_path': str(obj), 'resolved_path': str(obj.resolve()), 'object_bytes': obj.stat().st_size,
        'current_resolver_hash_matched': True, 'inherited_c10_object_hash_matched': True,
        'source_object_binding': False, 'source_compile_origin': 'NOT_ESTABLISHED_BY_THIS_CHECKPOINT',
        'binding_basis': 'Current actual object matches inherited C10 and historical accepted-use hash; source-to-object compilation provenance is not claimed.',
        'historical_use_evidence': 'evidence/historical/' + name + '.runtime-use.json',
        'recompiled_existing': False, 'historical_kernel_replayed_this_turn': False})
assert len(runtime) == 23 and len({r['module'] for r in runtime}) == 23
write(ROOT / 'resolved-runtime-object-manifest.json', runtime)
edges = json.loads((ROOT / 'direct-dependency-edges.json').read_text())
report = {'status': 'PASS_WITH_EXPLICIT_INHERITED_SOURCE_PROVENANCE_LIMIT', 'base_commit': BASE,
    'new_module': MODULE, 'new_public_declarations': 1, 'new_private_helpers': 2,
    'source_sha256': EXPECTED_SOURCE, 'source_git_blob': blob(ROOT / 'src/ImbalancedChen' / (NAME + '.lean')),
    'olean_sha256': result['olean_sha256'], 'ilean_sha256': result['ilean_sha256'],
    'named_source_object_pairs_bound': len(rows), 'named_runtime_objects_checked': len(runtime),
    'runtime_only_donors': ['ImbalancedChen.ActualSmallRosser', 'ImbalancedChen.SmallRoughAttachment'],
    'new_modules_compiled': 1, 'old_modules_recompiled': 0, 'direct_edges': len(edges),
    'direct_edges_by_kind': {k: sum(e.startswith('DIRECT_EDGE|' + k + '|') for e in edges) for k in ['type', 'value']},
    'actual_original_coefficient_identity_checked': True, 'full_production_transitive_dag_accepted': False,
    'historical_sources': 'Use recorded actual source bytes for the 21 bound pairs. Do not attribute current working-branch source to the two runtime-only donor objects.',
    'mathematical_axiom_or_external_input_added': False}
write(evidence / 'binding-report.json', report)
print('FINITE_BINDING_AUDIT_PASS ' + json.dumps(report), flush=True)
