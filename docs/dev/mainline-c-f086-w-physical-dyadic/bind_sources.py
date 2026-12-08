"""Bind the finite C13 actual-dyadic source/object set without compiling.

Reuse 22 C12 bindings, add the actual adapter, the repaired existing
dyadic supplier and its historical numeric donor. Keep three explicitly
named runtime-only provenance limits. This is not a full production DAG.
"""
from pathlib import Path
import hashlib
import json
import shutil

ROOT = Path('/workspace/c-f086-w-physical-dyadic-20261208')
PREVIOUS = Path('/workspace/c-f086-w-physical-coprime-20261208')
SUPPLIER = Path('/workspace/c-f086-w-dyadic-supplier-20261208-v2')
BASE = '2cf074f26dafbb756cf4fdfc6c3110afc9ccaf01'
NAME = 'P5OriginalWPhysicalDyadic'
SUPPLIER_NAME = 'P5UniqueHalfOpenDyadicFactors'
NUMERIC_NAME = 'P5ZU1011OriginalFifteenMediumNumericGates'
MODULE = 'ImbalancedChen.' + NAME
SOURCE_BINDINGS = '440448dfa2bdc3c890be34c876a71ec160009ea624cfeaebfc6a1efaa81583af'
RUNTIME_BINDINGS = '7b6ada2b9c3811c526c828bb859701517292794b440ea086d318f360264895a0'
EXPECTED = {
    NAME: {
        'source': '29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19',
        'olean': 'c5f23d44023dfb4d623610d84df37e9b480a1845f941ae3ec6ea61ea4446d515',
        'ilean': 'd2f75d782909b25c55695471ac95d3db0cadda33b8dca5cfa71c987f419a2ce0',
        'declarations': 4, 'edges': 550, 'attempts': 1,
    },
    SUPPLIER_NAME: {
        'source': 'd28a24f92b0704a85313805ac89ab2368b207d9a7fec42f38cd10a531f3b6312',
        'olean': 'fb67eeb0760f2fe3f2af57f5dfedaac15fa86324f1a1116d54425430612058c7',
        'ilean': '16a146da8314d52387adeb7a16bc1575b033228da79f79c7f43ae1b87aba99ae',
        'declarations': 16, 'edges': 893, 'attempts': 2,
    },
}
DRIVER_HASHES = {
    'AuditWPhysicalDyadic.lean': '84ba9385871be298df83df128bd1977411b1b90388c23c67760535bdb5b06bb6',
    'ResolveWPhysicalDyadicImports.lean': 'e0d5f30333747bf289b02e72cd50d90f462592274d9186dfb9ae31d6774250a3',
    'AuditDyadicSupplier.lean': '16fa4e9fae19395300a04442abf899ac2cacdfb6ae6ce077d5d8546d7cb007ce',
    'ResolveDyadicSupplierImports.lean': 'd0ed48eeacaa6713d0dfa37545b2f1e30ed08b0df1ceaaf7306931023fb39e39',
}
SUPPLIER_DRIVER_HASH = 'da909de7dc007e70db3a218ef679130a2314da5602efab735c1830b478566c87'
NUMERIC_SOURCE = '9a085fc0a248957dff974e3c5db284506cb922bbceca0b36a3858f53ed5898ae'
NUMERIC_BLOB = '2f1d3adac0361c0fbebaa57605ade4ee341e414a'
NUMERIC_OBJECT = 'c355191d28eab1797aafb8871620c8624a636be4e206fb971fb480bc7f388fff'
NUMERIC_RECEIPT = '0d54822164163393d5f5be9460c790bca9b8b4c604ac55fcd17e435dfb866eb7'
PART3_OBJECT = '55af2133b4f6910088f909d5642f354c367a6cc6d9e5d7814a547550b41ab907'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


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


def acceptance(root, name):
    expected = EXPECTED[name]
    result = json.loads((root / 'replay-result.json').read_text())
    assert result['status'] == 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING'
    assert result['module'] == 'ImbalancedChen.' + name
    assert result['source_sha256'] == expected['source']
    assert result['olean_sha256'] == expected['olean']
    assert result['ilean_sha256'] == expected['ilean']
    assert result['prior_modules_recompiled'] == 0
    assert result['source_attempts'] == expected['attempts']
    assert len(result['axioms']) == expected['declarations']
    assert len({row[0] for row in result['axioms']}) == expected['declarations']
    for _, axioms in result['axioms']:
        assert {part.strip().split('.{', 1)[0] for part in axioms.split(',') if part.strip()} <= {
            'propext', 'Classical.choice', 'Quot.sound'}
    receipts = json.loads((root / 'replay-receipts.json').read_text())
    assert len(receipts) == 4 and {r['gate'] for r in receipts} == {'compile', 'audit', 'resolution', 'kernel'}
    for receipt in receipts:
        assert receipt['exit'] == 0
        assert receipt['log_sha256'] == sha(root / 'logs' / (receipt['gate'] + '.log'))
    edges = json.loads((root / 'direct-dependency-edges.json').read_text())
    assert len(edges) == expected['edges'] == result['direct_edges']
    assert edges == [line for line in (root / 'logs/audit.log').read_text().splitlines()
                     if line.startswith('DIRECT_EDGE|')]
    assert all(edge.startswith(('DIRECT_EDGE|type|', 'DIRECT_EDGE|value|')) for edge in edges)
    source = root / 'src/ImbalancedChen' / (name + '.lean')
    obj = root / 'lib/ImbalancedChen' / (name + '.olean')
    assert sha(source) == expected['source']
    assert not obj.is_symlink() and obj.resolve().is_relative_to(root)
    assert sha(obj) == expected['olean'] and sha(obj.with_suffix('.ilean')) == expected['ilean']
    return result, receipts, edges


result, receipts, edges = acceptance(ROOT, NAME)
supplier_result, supplier_receipts, supplier_edges = acceptance(SUPPLIER, SUPPLIER_NAME)
assert result['previously_unverified_supplier_compiled'] == 1
assert result['supplier_recompiled_for_actual_adapter'] is False
assert len(result['generated_internal_declarations']) == 1
assert supplier_result['classification'] == 'MINIMAL_EXISTING_PROOF_REPAIR_AND_VERIFICATION'
assert supplier_result['source_modified'] is True
for filename, digest in DRIVER_HASHES.items():
    assert sha(ROOT / 'src' / filename) == digest, filename
for filename in ['AuditDyadicSupplier.lean', 'ResolveDyadicSupplierImports.lean']:
    assert sha(SUPPLIER / 'src' / filename) == DRIVER_HASHES[filename]
assert sha(SUPPLIER / 'verify_dyadic_supplier.py') == SUPPLIER_DRIVER_HASH

evidence = ROOT / 'evidence'
evidence.mkdir(exist_ok=True)
old_source_path = PREVIOUS / 'resolved-source-object-manifest.json'
old_runtime_path = PREVIOUS / 'resolved-runtime-object-manifest.json'
assert sha(old_source_path) == SOURCE_BINDINGS and sha(old_runtime_path) == RUNTIME_BINDINGS
old_sources = json.loads(old_source_path.read_text())
old_runtime = json.loads(old_runtime_path.read_text())
assert len(old_sources) == 22 and len(old_runtime) == 24
assert json.loads((PREVIOUS / 'restore-acceptance.json').read_text())['status'] == 'PASS'
prior_evidence = []
for filename, target in [
    ('resolved-source-object-manifest.json', 'prior-c12-source-bindings.json'),
    ('resolved-runtime-object-manifest.json', 'prior-c12-runtime-bindings.json'),
    ('replay-result.json', 'prior-c12-replay-result.json'),
    ('replay-receipts.json', 'prior-c12-replay-receipts.json'),
    ('restore-acceptance.json', 'prior-c12-restore-acceptance.json'),
    ('archive-metadata.json', 'prior-c12-archive-metadata.json'),
    ('evidence/binding-report.json', 'prior-c12-binding-report.json'),
    ('src/ImbalancedChen/P5OriginalWPhysicalCoprime.lean', 'P5OriginalWPhysicalCoprime.lean'),
]:
    prior_evidence.append(copy_checked(PREVIOUS / filename, evidence / target))

supplier_evidence = []
for filename in ['replay-result.json', 'replay-receipts.json', 'direct-dependency-edges.json',
                 'lean-path.txt', 'verify_dyadic_supplier.py'] + [
                     'logs/' + gate + '.log' for gate in ['compile', 'audit', 'resolution', 'kernel']]:
    supplier_evidence.append(copy_checked(SUPPLIER / filename, evidence / 'dyadic-supplier' / filename))
write(evidence / 'dyadic-supplier/copied-evidence-manifest.json', supplier_evidence)

resolution = (ROOT / 'logs/resolution.log').read_text().splitlines()


def resolved(name):
    paths = [Path(p.strip()) for p in resolution if p.strip().endswith('/' + name + '.olean')]
    assert len(paths) == 1, (name, paths)
    assert paths[0] == ROOT / 'lib/ImbalancedChen' / (name + '.olean'), paths[0]
    return paths[0]


def object_fields(obj):
    return {'resolver_path': str(obj), 'resolved_path': str(obj.resolve()),
            'object_bytes': obj.stat().st_size, 'current_resolver_hash_matched': True}


new_source = ROOT / 'src/ImbalancedChen' / (NAME + '.lean')
new_object = resolved(NAME)
assert not new_object.is_symlink() and sha(new_object) == EXPECTED[NAME]['olean']
rows = [{
    'module': MODULE, 'source_path': str(new_source), 'source_sha256': sha(new_source),
    'source_git_blob': blob(new_source), 'object_sha256': sha(new_object),
    'ilean_sha256': sha(new_object.with_suffix('.ilean')),
    'reused': False, 'source_object_binding': True, 'recompiled_existing': False,
    'binding_basis': 'Exact actual adapter source strict compile, all four declaration audits, resolution and independent kernel PASS; first source attempt.',
    **object_fields(new_object),
}]

supplier_source = ROOT / 'src/ImbalancedChen' / (SUPPLIER_NAME + '.lean')
supplier_object = resolved(SUPPLIER_NAME)
assert sha(supplier_source) == EXPECTED[SUPPLIER_NAME]['source']
assert sha(supplier_source) == sha(SUPPLIER / 'src/ImbalancedChen' / (SUPPLIER_NAME + '.lean'))
assert not supplier_object.is_symlink() and supplier_object.resolve().is_relative_to(ROOT)
assert sha(supplier_object) == EXPECTED[SUPPLIER_NAME]['olean']
assert sha(supplier_object.with_suffix('.ilean')) == EXPECTED[SUPPLIER_NAME]['ilean']
rows.append({
    'module': 'ImbalancedChen.' + SUPPLIER_NAME, 'source_path': str(supplier_source),
    'source_sha256': sha(supplier_source), 'source_git_blob': blob(supplier_source),
    'object_sha256': sha(supplier_object), 'ilean_sha256': sha(supplier_object.with_suffix('.ilean')),
    'reused': True, 'source_object_binding': True, 'recompiled_existing': False,
    'classification': 'MINIMAL_EXISTING_PROOF_REPAIR_AND_VERIFICATION',
    'previously_unverified_supplier_compiled_this_turn': True,
    'supplier_recompiled_for_actual_adapter': False,
    'binding_basis': 'Repaired existing supplier strictly compiled and all 16 declarations audited, then independently kernel checked in its isolated v2 root; exact accepted object bytes copied into the actual adapter namespace.',
    'supplier_acceptance_evidence': 'evidence/dyadic-supplier/replay-result.json',
    'supplier_acceptance_evidence_sha256': sha(evidence / 'dyadic-supplier/replay-result.json'),
    **object_fields(supplier_object),
})

for old in old_sources:
    name = old['module'].split('.')[-1]
    source, obj = Path(old['source_path']), resolved(name)
    assert sha(source) == old['source_sha256'] and blob(source) == old['source_git_blob']
    assert obj.is_symlink() and sha(obj) == old['object_sha256']
    assert sha(PREVIOUS / 'lib/ImbalancedChen' / (name + '.olean')) == old['object_sha256']
    row = {key: old[key] for key in ['module', 'source_path', 'source_sha256', 'source_git_blob', 'object_sha256']}
    row.update(reused=True, source_object_binding=True,
        binding_basis='Exact accepted C12 finite named source/object binding; current source and resolved object bytes remeasured.',
        prior_binding_manifest='evidence/prior-c12-source-bindings.json',
        prior_binding_manifest_sha256=SOURCE_BINDINGS, prior_binding_commit=BASE,
        inherited_c12_object_hash_matched=True, recompiled_existing=False,
        historical_kernel_replayed_this_turn=False, **object_fields(obj))
    for key in ['working_branch_source_sha256', 'working_branch_source_git_blob', 'actual_source_equals_working_branch']:
        if key in old:
            row[key] = old[key]
    rows.append(row)

numeric_source = evidence / 'historical/numeric-gates/source.lean'
numeric_receipt = evidence / 'historical/numeric-gates/receipt.json'
assert sha(numeric_source) == NUMERIC_SOURCE and blob(numeric_source) == NUMERIC_BLOB
assert sha(numeric_receipt) == NUMERIC_RECEIPT
numeric_record = json.loads(numeric_receipt.read_text())
matches = [row for row in numeric_record['modules'] if row['module'] == NUMERIC_NAME]
assert len(matches) == 1
numeric = matches[0]
assert numeric['source_sha256'] == NUMERIC_SOURCE and numeric['compiled_source_blob'] == NUMERIC_BLOB
assert numeric['olean_sha256'] == NUMERIC_OBJECT and numeric['strict'] == numeric['kernel'] == 'PASS'
numeric_object = resolved(NUMERIC_NAME)
assert numeric_object.is_symlink() and sha(numeric_object) == NUMERIC_OBJECT
assert sha(numeric_object.with_suffix('.ilean')) == numeric['ilean_sha256']
assert sha(PREVIOUS / 'lib/ImbalancedChen' / (NUMERIC_NAME + '.olean')) == NUMERIC_OBJECT
rows.append({
    'module': 'ImbalancedChen.' + NUMERIC_NAME, 'source_path': str(numeric_source),
    'source_sha256': NUMERIC_SOURCE, 'source_git_blob': NUMERIC_BLOB,
    'object_sha256': NUMERIC_OBJECT, 'ilean_sha256': numeric['ilean_sha256'],
    'reused': True, 'source_object_binding': True, 'recompiled_existing': False,
    'historical_kernel_replayed_this_turn': False, 'inherited_c12_object_hash_matched': True,
    'binding_basis': 'Exact historical presieved-medium compiled-source blob, source SHA and strict/kernel PASS receipt match the current inherited numeric object; original pre-repair remote blob is not used as the compile input.',
    'historical_binding_evidence': 'evidence/historical/numeric-gates/receipt.json',
    'historical_binding_evidence_sha256': NUMERIC_RECEIPT,
    'historical_base_commit': numeric_record['base_commit'],
    'historical_original_remote_blob': numeric['original_remote_blob'],
    **object_fields(numeric_object),
})
assert len(rows) == 25 and len({row['module'] for row in rows}) == 25
write(ROOT / 'resolved-source-object-manifest.json', rows)

runtime = list(rows)
unbound = [row for row in old_runtime if not row['source_object_binding']]
assert {row['module'] for row in unbound} == {'ImbalancedChen.ActualSmallRosser', 'ImbalancedChen.SmallRoughAttachment'}
for old in unbound:
    name = old['module'].split('.')[-1]
    obj = resolved(name)
    assert obj.is_symlink() and sha(obj) == old['object_sha256']
    assert sha(PREVIOUS / 'lib/ImbalancedChen' / (name + '.olean')) == old['object_sha256']
    row = dict(old)
    row.update(inherited_c12_object_hash_matched=True, source_object_binding=False,
        recompiled_existing=False, prior_runtime_manifest='evidence/prior-c12-runtime-bindings.json',
        prior_runtime_manifest_sha256=RUNTIME_BINDINGS, prior_binding_commit=BASE,
        binding_basis='Exact inherited C12 runtime object and its historical-use evidence; no historical compile-source binding is asserted.',
        **object_fields(obj))
    prior_evidence.append(copy_checked(PREVIOUS / row['historical_use_evidence'], ROOT / row['historical_use_evidence']))
    runtime.append(row)

part3_object = resolved('Part3DistributionTargets')
assert part3_object.is_symlink() and sha(part3_object) == PART3_OBJECT
assert sha(PREVIOUS / 'lib/ImbalancedChen/Part3DistributionTargets.olean') == PART3_OBJECT
runtime.append({
    'module': 'ImbalancedChen.Part3DistributionTargets', 'object_sha256': PART3_OBJECT,
    'reused': True, 'source_object_binding': False,
    'source_compile_origin': 'HISTORICAL_COMPILE_SOURCE_UNBOUND',
    'recompiled_existing': False, 'historical_kernel_replayed_this_turn': False,
    'inherited_c12_object_hash_matched': True,
    'binding_basis': 'Exact existing runtime object remeasured through the actual adapter resolver; bounded local historical review did not establish its compile-source provenance.',
    'reviewed_current_source_sha256': 'a0b43f877bb7bcdf7606e19281521a0165538c08c0495a2a3e2d58b66aeb08cc',
    'reviewed_current_source_git_blob': '178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6',
    'current_source_review_only': True,
    'current_source_assigned_as_historical_compile_input': False,
    **object_fields(part3_object),
})
assert len(runtime) == 28 and len({row['module'] for row in runtime}) == 28
write(ROOT / 'resolved-runtime-object-manifest.json', runtime)
write(evidence / 'prior-c12-copied-evidence-manifest.json', prior_evidence)

report = {
    'status': 'PASS_WITH_EXPLICIT_SOURCE_PROVENANCE_LIMITS', 'base_commit': BASE,
    'new_module': MODULE, 'new_public_declarations': 1, 'new_private_helpers': 2,
    'new_generated_internal_declarations': 1, 'new_declarations_audited': 4,
    'source_sha256': sha(new_source), 'source_git_blob': blob(new_source),
    'olean_sha256': result['olean_sha256'], 'ilean_sha256': result['ilean_sha256'],
    'named_source_object_pairs_bound': len(rows), 'inherited_c12_bindings': len(old_sources),
    'named_runtime_objects_checked': len(runtime),
    'runtime_only_donors': [row['module'] for row in runtime if not row['source_object_binding']],
    'new_modules_compiled': 1, 'previously_unverified_supplier_modules_compiled': 1,
    'total_target_modules_compiled': 2, 'old_modules_recompiled': 0,
    'supplier_recompiled_for_actual_adapter': False,
    'existing_supplier_module': 'ImbalancedChen.' + SUPPLIER_NAME,
    'existing_supplier_classification': supplier_result['classification'],
    'existing_supplier_declarations_audited': 16, 'existing_supplier_direct_edges': len(supplier_edges),
    'existing_supplier_direct_edges_by_kind': {kind: sum(edge.startswith('DIRECT_EDGE|' + kind + '|')
        for edge in supplier_edges) for kind in ['type', 'value']},
    'direct_edges': len(edges),
    'direct_edges_by_kind': {kind: sum(edge.startswith('DIRECT_EDGE|' + kind + '|')
        for edge in edges) for kind in ['type', 'value']},
    'existing_supplier_evidence_copied_and_hash_checked': True,
    'actual_original_coefficient_identity_checked': True,
    'full_production_transitive_dag_accepted': False,
    'historical_sources': '22 C12 bindings plus exact actual adapter, repaired existing dyadic supplier and historically bound numeric donor; ActualSmallRosser, SmallRoughAttachment and Part3DistributionTargets remain runtime-only. Current unbound source is not assigned retroactively to an old object.',
    'mathematical_axiom_or_external_input_added': False,
}
write(evidence / 'binding-report.json', report)
print('FINITE_BINDING_AUDIT_PASS ' + json.dumps(report), flush=True)
