"""Bind the finite C14 same-mesh numeric adapter without compiling.

Keep all 25 C13 source/object bindings and three explicit runtime-only
limits. Add exactly the new adapter and three historical geometry donors.
New objects are checked against the successful replay and actual bytes;
old sources are never inferred from current working-tree text.
"""
from pathlib import Path, PurePosixPath
import hashlib
import json
import shutil
import tarfile

ROOT = Path('/workspace/c-f086-w-mesh-numeric-20261208')
PREVIOUS = Path('/workspace/c-f086-w-physical-dyadic-20261208')
NAME = 'P5OriginalWMeshNumericGates'
MODULE = 'ImbalancedChen.' + NAME
BASE = 'bcaa1a5ba47b3404c6241705fed29de0fcbc2d0d'
SOURCE_BINDINGS = 'b8f23bbb6bbe0555eab2cbb9d3164a3c52193a0a932552e8d1596be3b3f17d81'
RUNTIME_BINDINGS = 'f3c37be27f78048f0a8a9f11ac5a33fdcf8f75426fb63c99fa07fcff1e82eb2c'
CANDIDATE_HASH = 'cc464f4418905d19593fe0b0f2e7a55ed002fd2ed511c82ed97de1a1ddbad38d'
DRIVER_HASHES = {
    'AuditWMeshNumericGates.lean': 'a1f69cc5952f7570799c51baebd03321f84123a7680d0928ed4426c6cf553229',
    'ResolveWMeshNumericGatesImports.lean': '7530d7d22a70afe2de59e267cbbd8e5ef573b171bb4b54686b1fbf0a5cd86d19',
}
ARCHIVE = Path('/workspace/c-f086-w-geometry-20261207/f086-w16-halfopen-geometry-20261207.tar.gz')
ARCHIVE_HASH = 'd4d01580df3315829fddbb31b7096a9d285c4af2218656c8dbbd7b5bdad677fd'
GEO = 'P5OriginalWWholeAtomGeometry'
GATE = 'P5PresievedRoughGateMeshReserve'
ARITH = 'P5OriginalPresievedOuterAtomArithmetic'
DONORS = {
    GEO: {
        'source': 'eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb',
        'blob': '182755402c53c100fe6f74c0d4177f6496dd2f3e',
        'olean': '538a781d608444c7749ffdaf57745e9fbf23474fdcd6da56eec9762add2783da',
        'ilean': 'c87371bc54944b5a797d6b8d2ff5eac1bb60db270b561104d0c9be4235e1ed3b',
        'source_path': '/workspace/c-f086-w-geometry-20261207/src/ImbalancedChen/P5OriginalWWholeAtomGeometry.lean',
    },
    GATE: {
        'source': 'a448d8bc7c28b875da608422153a79fbf1d2141a25d1f6b9ca0f2af7005a5c8c',
        'blob': 'ab46c2d075797d6ff73dc0b7c5294ef17d38fc29',
        'olean': 'b1d85829457f82a85e9b001d05936839a043cec030205f839f46d82766d2a631',
        'ilean': '0605b23d008a216b37953576ac879604599a5a689062e7f38f843b46291327b2',
        'source_path': '/workspace/c-f086-w-physical-family-20261207/evidence/mesh-donors/rough-gate/P5PresievedRoughGateMeshReserve.accepted.lean',
    },
    ARITH: {
        'source': '4a34cb54250891f31495bc5d206500ee580c7c2e68d0d78ce43e8afe32114c70',
        'blob': '03def1ab1a37484194e651e3a6e29fcb20cfcfab',
        'olean': '53bf09a918314395c097ed1bc0e19b181b5c33831e21dcc0972804958916a7e7',
        'ilean': 'd86f09f5853e8a07ada5f53f8fc10a0ed57176d56a59fd4d4c3f1e549e0d3cc6',
    },
}
EVIDENCE_HASHES = {
    'geometry-accepted-checkpoint.json': 'af69e4c86ab6a3781a201081c9c41a05b608b27f8a9d66b3f6be0d891a3c7377',
    'geometry-resolver-binding.json': 'ef053bcfffec62c8cbe654e6751b34981e472336fdfafcba1d716de40ad91484',
    'geometry-current-kernel.json': '021633976d042929be33ba0dd41e7ea3c195e25d775dcfc2f11aaa1881f83105',
    'geometry-current-kernel.log': 'f6918b18297bdccf5555f4cdc6c4ea52360be48e6a51ee6855f4d4c2557e2364',
    'c5-log-prime-bindings.json': '577ac9a66bcfe16eed354e50963ce5538e01273001f89e3e8434c7bcd41c17fe',
    'c6-source-bindings.json': '8f4659652006b53d97b7fe207e7471cb9ae479c804e0f7a775604d41c9185a33',
    GEO + '.accepted.lean': DONORS[GEO]['source'],
    'copied-local-evidence-manifest.json': 'b67e09f7270a74e7c50a53d5ed23a418a795eaafb663279496fb135f75df1153',
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob_bytes(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def blob(path):
    return blob_bytes(path.read_bytes())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def copy_checked(source, target):
    digest = sha(source)
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        assert target.is_file() and not target.is_symlink() and sha(target) == digest, target
    else:
        shutil.copyfile(source, target)
    assert sha(target) == digest and target.stat().st_size == source.stat().st_size
    return {'path': str(target.relative_to(ROOT)), 'source_path': str(source),
            'sha256': digest, 'bytes': target.stat().st_size}


def freeze_bytes(data, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        assert target.is_file() and not target.is_symlink() and target.read_bytes() == data, target
    else:
        target.write_bytes(data)
    return target


# The manifest must be uploaded beside this script in ROOT; never infer
# a new source identity from an unchecked replay result alone.
candidate_path = ROOT / 'candidate-manifest.json'
assert sha(candidate_path) == CANDIDATE_HASH
candidate = json.loads(candidate_path.read_text())
assert candidate['module'] == MODULE and candidate['base_commit'] == BASE
assert candidate['public_theorems'] == ['exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates']
assert candidate['private_helpers'] == ['actual_W_outer_mesh_numeric_geometry']
assert candidate['new_definitions'] == 0 and candidate['source_attempt'] == 1
assert candidate['header_preservation']['status'] == 'PASS_BYTE_IDENTICAL_AFTER_REMOVING_ONLY_NEW_BUDGET_AND_NUMERIC_CONJUNCTS'
assert candidate['header_preservation']['accepted_C10_header_sha256'] == candidate['header_preservation']['recovered_header_sha256']
for filename, digest in DRIVER_HASHES.items():
    assert sha(ROOT / 'src' / filename) == digest, filename

result = json.loads((ROOT / 'replay-result.json').read_text())
assert result['status'] == 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING'
assert result['module'] == MODULE and result['source_sha256'] == candidate['source_sha256']
assert result['prior_modules_recompiled'] == 0 and result['source_attempts'] == candidate['source_attempt']
ns = 'ImbalancedChen.P5Z.OriginalWMeshNumericGates.'
private_prefix = '_private.ImbalancedChen.P5OriginalWMeshNumericGates.0.' + ns
expected_declarations = {ns + name for name in candidate['public_theorems']} | {
    private_prefix + name for name in candidate['private_helpers']}
generated = set(result['generated_internal_declarations'])
assert all(name.startswith(private_prefix) and '._proof_' in name for name in generated)
assert {row[0] for row in result['axioms']} == expected_declarations | generated
assert len(result['axioms']) == len(expected_declarations) + len(generated)
for _, axioms in result['axioms']:
    assert {part.strip().split('.{', 1)[0] for part in axioms.split(',') if part.strip()} <= {
        'propext', 'Classical.choice', 'Quot.sound'}
receipts = json.loads((ROOT / 'replay-receipts.json').read_text())
assert len(receipts) == 4 and {r['gate'] for r in receipts} == {'compile', 'audit', 'resolution', 'kernel'}
for receipt in receipts:
    assert receipt['exit'] == 0
    assert receipt['log_sha256'] == sha(ROOT / 'logs' / (receipt['gate'] + '.log'))
edges = json.loads((ROOT / 'direct-dependency-edges.json').read_text())
assert len(edges) == result['direct_edges']
assert edges == [line for line in (ROOT / 'logs/audit.log').read_text().splitlines()
                 if line.startswith('DIRECT_EDGE|')]
assert all(edge.startswith(('DIRECT_EDGE|type|', 'DIRECT_EDGE|value|')) for edge in edges)

evidence = ROOT / 'evidence'
geometry_evidence = evidence / 'geometry-suppliers'
evidence.mkdir(exist_ok=True)
for filename, digest in EVIDENCE_HASHES.items():
    assert sha(geometry_evidence / filename) == digest, filename
copied_local = json.loads((geometry_evidence / 'copied-local-evidence-manifest.json').read_text())
assert len(copied_local) == 7
for row in copied_local:
    path = ROOT / row['evidence_path']
    assert path.resolve().is_relative_to(geometry_evidence.resolve())
    assert sha(path) == row['sha256'] and path.stat().st_size == row['bytes']

old_source_path = PREVIOUS / 'resolved-source-object-manifest.json'
old_runtime_path = PREVIOUS / 'resolved-runtime-object-manifest.json'
assert sha(old_source_path) == SOURCE_BINDINGS and sha(old_runtime_path) == RUNTIME_BINDINGS
old_sources = json.loads(old_source_path.read_text())
old_runtime = json.loads(old_runtime_path.read_text())
assert len(old_sources) == 25 and len(old_runtime) == 28
assert len({row['module'] for row in old_sources}) == 25
assert len({row['module'] for row in old_runtime}) == 28
assert json.loads((PREVIOUS / 'restore-acceptance.json').read_text())['status'] == 'PASS'
prior_evidence = []
for filename, target in [
    ('resolved-source-object-manifest.json', 'prior-c13-source-bindings.json'),
    ('resolved-runtime-object-manifest.json', 'prior-c13-runtime-bindings.json'),
    ('replay-result.json', 'prior-c13-replay-result.json'),
    ('replay-receipts.json', 'prior-c13-replay-receipts.json'),
    ('restore-acceptance.json', 'prior-c13-restore-acceptance.json'),
    ('archive-metadata.json', 'prior-c13-archive-metadata.json'),
    ('evidence/binding-report.json', 'prior-c13-binding-report.json'),
    ('src/ImbalancedChen/P5OriginalWPhysicalDyadic.lean', 'P5OriginalWPhysicalDyadic.lean'),
]:
    prior_evidence.append(copy_checked(PREVIOUS / filename, evidence / target))

resolution = (ROOT / 'logs/resolution.log').read_text().splitlines()
expected_modules = {row['module'] for row in old_runtime} | {
    MODULE, *('ImbalancedChen.' + name for name in DONORS)}
assert len(expected_modules) == 32
imports = {line.removeprefix('import ').strip() for line in
           (ROOT / 'src/ResolveWMeshNumericGatesImports.lean').read_text().splitlines()
           if line.startswith('import ')}
assert imports == expected_modules, (imports - expected_modules, expected_modules - imports)
resolved_modules = {'ImbalancedChen.' + Path(line.strip()).stem for line in resolution
                    if '/ImbalancedChen/' in line and line.strip().endswith('.olean')}
assert resolved_modules == expected_modules


def resolved(name):
    paths = [Path(line.strip()) for line in resolution
             if line.strip().endswith('/' + name + '.olean')]
    assert len(paths) == 1, (name, paths)
    assert paths[0] == ROOT / 'lib/ImbalancedChen' / (name + '.olean'), paths[0]
    return paths[0]


def object_fields(obj):
    return {'resolver_path': str(obj), 'resolved_path': str(obj.resolve()),
            'object_bytes': obj.stat().st_size, 'current_resolver_hash_matched': True}


new_source = ROOT / 'src/ImbalancedChen' / (NAME + '.lean')
new_object = resolved(NAME)
assert sha(new_source) == candidate['source_sha256']
assert new_source.stat().st_size == candidate['source_bytes']
assert not new_object.is_symlink() and new_object.resolve().is_relative_to(ROOT)
assert sha(new_object) == result['olean_sha256']
assert sha(new_object.with_suffix('.ilean')) == result['ilean_sha256']
rows = [{
    'module': MODULE, 'source_path': str(new_source), 'source_sha256': sha(new_source),
    'source_git_blob': blob(new_source), 'object_sha256': sha(new_object),
    'ilean_sha256': sha(new_object.with_suffix('.ilean')),
    'reused': False, 'source_object_binding': True, 'recompiled_existing': False,
    'binding_basis': 'Exact original same-mesh numeric adapter passed strict compile, complete declaration/axiom audit, resolution and independent kernel; source bytes match the frozen candidate manifest.',
    **object_fields(new_object),
}]

for old in old_sources:
    name = old['module'].split('.')[-1]
    source, obj = Path(old['source_path']), resolved(name)
    assert sha(source) == old['source_sha256'] and blob(source) == old['source_git_blob']
    assert obj.is_symlink() and sha(obj) == old['object_sha256']
    assert sha(PREVIOUS / 'lib/ImbalancedChen' / (name + '.olean')) == old['object_sha256']
    if 'ilean_sha256' in old:
        assert sha(obj.with_suffix('.ilean')) == old['ilean_sha256']
    row = dict(old)
    row.update(reused=True, source_object_binding=True,
        historical_binding_basis=old['binding_basis'],
        binding_basis='Exact accepted C13 finite named source/object binding; original source and current resolved bytes remeasured; the full prior record is retained in the copied C13 manifest.',
        prior_binding_manifest='evidence/prior-c13-source-bindings.json',
        prior_binding_manifest_sha256=SOURCE_BINDINGS, prior_binding_commit=BASE,
        inherited_c13_object_hash_matched=True, recompiled_existing=False,
        historical_kernel_replayed_this_turn=False, classification_this_turn='REUSED_ACCEPTED',
        **object_fields(obj))
    if 'previously_unverified_supplier_compiled_this_turn' in row:
        row['historical_supplier_compiled_in_c13'] = row['previously_unverified_supplier_compiled_this_turn']
        row['previously_unverified_supplier_compiled_this_turn'] = False
    # Preserve explicitly named old provenance files without copying a full DAG.
    for field in ['supplier_acceptance_evidence', 'historical_binding_evidence']:
        if field in old:
            rel = Path(old[field])
            assert not rel.is_absolute() and '..' not in rel.parts
            prior_evidence.append(copy_checked(PREVIOUS / rel, ROOT / rel))
    rows.append(row)

# Confirm every historical donor hash against its accepted checkpoint.
checkpoint = json.loads((geometry_evidence / 'geometry-accepted-checkpoint.json').read_text())
assert checkpoint['module'] == 'ImbalancedChen.' + GEO
assert checkpoint['strict'] == checkpoint['kernel'] == 'PASS' and checkpoint['compile_exit'] == 0
assert checkpoint['source_sha256'] == DONORS[GEO]['source']
assert checkpoint['compiled_source_blob'] == DONORS[GEO]['blob']
assert checkpoint['olean_sha256'] == DONORS[GEO]['olean']
assert checkpoint['ilean_sha256'] == DONORS[GEO]['ilean']
historical_records = {row['module']: row for row in checkpoint['objects']}
for name in [GATE, ARITH]:
    old = historical_records[name]
    assert old['source_sha256'] == DONORS[name]['source']
    assert old['compiled_blob'] == DONORS[name]['blob']
    assert old['olean_sha256'] == DONORS[name]['olean']
    assert old['ilean_sha256'] == DONORS[name]['ilean']
    assert old['strict'] == old['kernel'] == 'PASS'
assert checkpoint['archive']['path'] == str(ARCHIVE)
assert checkpoint['archive']['sha256'] == ARCHIVE_HASH
assert checkpoint['archive']['bytes'] == 610338

geometry_origins = []
for name in [GEO, GATE]:
    donor = DONORS[name]
    source = Path(donor['source_path'])
    assert sha(source) == donor['source'] and blob(source) == donor['blob']
    target = geometry_evidence / (name + '.accepted.lean')
    entry = copy_checked(source, target)
    entry.update(module='ImbalancedChen.' + name,
        origin='EXACT_HISTORICAL_ACCEPTED_SOURCE_PATH', source_git_blob=blob(target))
    geometry_origins.append(entry)

# Read one pinned archive; extract only the Arithmetic source with its
# exact historical source SHA. No member path or current root is guessed.
assert ARCHIVE.is_file() and ARCHIVE.stat().st_size == 610338 and sha(ARCHIVE) == ARCHIVE_HASH
matching_members = []
with tarfile.open(ARCHIVE, 'r:gz') as archive:
    members = archive.getmembers()
    assert len(members) <= 10000, 'Unexpected historical archive scale.'
    for member in members:
        if not member.isfile() or not member.name.endswith('.lean'):
            continue
        path = PurePosixPath(member.name)
        assert not path.is_absolute() and '..' not in path.parts, member.name
        assert member.size <= 2_000_000, member.name
        handle = archive.extractfile(member)
        assert handle is not None
        data = handle.read()
        assert len(data) == member.size
        if hashlib.sha256(data).hexdigest() == DONORS[ARITH]['source']:
            assert blob_bytes(data) == DONORS[ARITH]['blob']
            matching_members.append({'member_name': member.name, 'bytes': len(data)})
            freeze_bytes(data, geometry_evidence / (ARITH + '.accepted.lean'))
assert matching_members, 'Exact historical Arithmetic source absent from the pinned archive.'
arithmetic_source = geometry_evidence / (ARITH + '.accepted.lean')
geometry_origins.append({
    'module': 'ImbalancedChen.' + ARITH, 'path': str(arithmetic_source.relative_to(ROOT)),
    'origin': 'EXACT_SOURCE_HASH_FOUND_IN_VERIFIED_HISTORICAL_ARCHIVE',
    'archive_path': str(ARCHIVE), 'archive_sha256': ARCHIVE_HASH, 'archive_bytes': 610338,
    'matching_regular_members': matching_members, 'sha256': sha(arithmetic_source),
    'source_git_blob': blob(arithmetic_source), 'bytes': arithmetic_source.stat().st_size,
})
write(geometry_evidence / 'source-origin-measurements.json', geometry_origins)

for name, donor in DONORS.items():
    source = geometry_evidence / (name + '.accepted.lean')
    obj = resolved(name)
    assert sha(source) == donor['source'] and blob(source) == donor['blob']
    assert obj.is_symlink() and sha(obj) == donor['olean']
    assert sha(obj.with_suffix('.ilean')) == donor['ilean']
    assert sha(PREVIOUS / 'lib/ImbalancedChen' / (name + '.olean')) == donor['olean']
    rows.append({
        'module': 'ImbalancedChen.' + name, 'source_path': str(source),
        'source_sha256': donor['source'], 'source_git_blob': donor['blob'],
        'object_sha256': donor['olean'], 'ilean_sha256': donor['ilean'],
        'reused': True, 'source_object_binding': True, 'recompiled_existing': False,
        'historical_kernel_replayed_this_turn': False, 'inherited_c13_object_hash_matched': True,
        'classification_this_turn': 'REUSED_ACCEPTED',
        'historical_binding_evidence': 'evidence/geometry-suppliers/geometry-accepted-checkpoint.json',
        'historical_binding_evidence_sha256': EVIDENCE_HASHES['geometry-accepted-checkpoint.json'],
        'source_origin_evidence': 'evidence/geometry-suppliers/source-origin-measurements.json',
        'source_origin_evidence_sha256': sha(geometry_evidence / 'source-origin-measurements.json'),
        'binding_basis': 'Exact historical accepted source blob/hash and strict/kernel PASS receipt match the current inherited object and ilean; source bytes frozen from the recorded path or the hash-verified historical archive.',
        **object_fields(obj),
    })
assert len(rows) == 29 and len({row['module'] for row in rows}) == 29
write(ROOT / 'resolved-source-object-manifest.json', rows)

runtime = list(rows)
unbound = [row for row in old_runtime if not row['source_object_binding']]
assert {row['module'] for row in unbound} == {
    'ImbalancedChen.ActualSmallRosser', 'ImbalancedChen.SmallRoughAttachment',
    'ImbalancedChen.Part3DistributionTargets'}
for old in unbound:
    name = old['module'].split('.')[-1]
    obj = resolved(name)
    assert obj.is_symlink() and sha(obj) == old['object_sha256']
    assert sha(PREVIOUS / 'lib/ImbalancedChen' / (name + '.olean')) == old['object_sha256']
    row = dict(old)
    row.update(inherited_c13_object_hash_matched=True, source_object_binding=False,
        recompiled_existing=False, historical_kernel_replayed_this_turn=False,
        prior_runtime_manifest='evidence/prior-c13-runtime-bindings.json',
        prior_runtime_manifest_sha256=RUNTIME_BINDINGS, prior_binding_commit=BASE,
        binding_basis='Exact inherited C13 runtime object and its retained historical-use/provenance limits; no historical compile-source binding is asserted.',
        **object_fields(obj))
    if 'historical_use_evidence' in old:
        rel = Path(old['historical_use_evidence'])
        assert not rel.is_absolute() and '..' not in rel.parts
        prior_evidence.append(copy_checked(PREVIOUS / rel, ROOT / rel))
    assert 'source_path' not in row and 'source_sha256' not in row
    runtime.append(row)
assert len(runtime) == 32 and {row['module'] for row in runtime} == expected_modules
write(ROOT / 'resolved-runtime-object-manifest.json', runtime)
write(evidence / 'prior-c13-copied-evidence-manifest.json', prior_evidence)

report = {
    'status': 'PASS_WITH_EXPLICIT_SOURCE_PROVENANCE_LIMITS', 'base_commit': BASE,
    'new_module': MODULE, 'new_public_declarations': len(candidate['public_theorems']),
    'new_private_helpers': len(candidate['private_helpers']),
    'new_generated_internal_declarations': len(generated), 'new_declarations_audited': len(result['axioms']),
    'source_sha256': sha(new_source), 'source_git_blob': blob(new_source),
    'olean_sha256': result['olean_sha256'], 'ilean_sha256': result['ilean_sha256'],
    'candidate_manifest_sha256': sha(candidate_path),
    'named_source_object_pairs_bound': len(rows), 'inherited_c13_bindings': len(old_sources),
    'added_historical_geometry_bindings': len(DONORS), 'named_runtime_objects_checked': len(runtime),
    'runtime_only_donors': [row['module'] for row in unbound],
    'source_binding_manifest_sha256': sha(ROOT / 'resolved-source-object-manifest.json'),
    'runtime_binding_manifest_sha256': sha(ROOT / 'resolved-runtime-object-manifest.json'),
    'new_modules_compiled': 1, 'old_modules_recompiled': 0,
    'previously_unverified_supplier_modules_compiled': 0,
    'historical_geometry_archive_sha256': ARCHIVE_HASH,
    'geometry_source_origin_evidence_sha256': sha(geometry_evidence / 'source-origin-measurements.json'),
    'direct_edges': len(edges),
    'direct_edges_by_kind': {kind: sum(edge.startswith('DIRECT_EDGE|' + kind + '|')
        for edge in edges) for kind in ['type', 'value']},
    'actual_original_coefficient_identity_checked': True,
    'same_mesh_budget_and_numeric_output': True,
    'full_production_transitive_dag_accepted': False,
    'historical_sources': 'All 25 accepted C13 source/object pairs retained; exact new adapter and three historically accepted geometry suppliers added. ActualSmallRosser, SmallRoughAttachment and Part3DistributionTargets remain runtime-only; current unbound source is not assigned retroactively to an old object.',
    'mathematical_axiom_or_external_input_added': False,
}
write(evidence / 'binding-report.json', report)
write(ROOT / 'binding-result.json', report)
print('FINITE_BINDING_AUDIT_PASS ' + json.dumps(report), flush=True)
