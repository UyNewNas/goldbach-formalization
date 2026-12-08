"""Bind only the C15 actual-bank numeric adapter; never compile or run Git.

Inherit the exact 29 strong C14 source/object pairs and three runtime-only
limits. Freeze the already accepted finite C14 evidence chain and source
bytes; do not reconstruct donors, reopen historical archives, or promote
unbound current source to a historical compiler input. The new declaration
count is derived from the actual complete type/value/axiom audit.
"""
from pathlib import Path
import hashlib
import json
import re
import shutil

ROOT = Path('/workspace/c-f086-w-dyadic-numeric-20261208-v2')
PREVIOUS = Path('/workspace/c-f086-w-mesh-numeric-20261208')
INPUT = Path('/workspace/c-f086-w-dyadic-numeric-input-20261208-v2')
NAME = 'P5OriginalWDyadicNumericGates'
MODULE = 'ImbalancedChen.' + NAME
NS = 'ImbalancedChen.P5Z.OriginalWDyadicNumericGates.'
PUBLIC = 'exists_actual_outerSigma_all_rank_mesh_W_with_dyadic_numeric_gates'
PRIVATE = 'dyadic_length_le_of_mem_indices'
PRIVATE_MODULE_PREFIX = '_private.' + MODULE + '.'
PRIVATE_PREFIX = PRIVATE_MODULE_PREFIX + '0.' + NS
BASE = '3ef1bcc85c9b992a0b1f55ec996582b036de7100'
SOURCE_BINDINGS = 'd4cf7c35f224d5410a81c6a87c82b29432fb28e859b82edba707ce43c1a16d51'
RUNTIME_BINDINGS = '84b8c1cd549926f1c1dc9537f72cc9e01d2c278a6dad214ac234eda70c8ee768'
INPUT_FILES = {
    'candidate-manifest.json': '2ddae044bf8fbe50cf1eae5259b89e4fc48ad150100e75a52de417fb583eb03c',
    'admission.json': 'fff0e214577a6e9aa3b82ff808f7a822daab6e587d6faffbaa60c3ebd121a5db',
    'header-binding.json': 'e8e8abc32764baa3bfb56cab0cb5b82acedbb4d05766368e9428a9fc8fc1e4c6',
    'replay.py': '8390b047e37e9975d19d5e0c5f1507d481eaabf53ccc9fbff5add9df85b5e051',
    'src/AuditWDyadicNumericGates.lean': '62350a207c2c235c0e36980519e80bb867b15bce751187fb84583e6a06312b61',
    'src/ResolveWDyadicNumericGatesImports.lean': '3df538d0ca5e00a6c79e5e76991a8ef9bdfff5d1bc846b1de4f8c554c375c78c',
    'src/ImbalancedChen/P5OriginalWDyadicNumericGates.lean': 'b4ec10fe336d0b100a09d393d781d15c2dd0899b7849e09a13cdc7ca67e02b52',
}
SOURCE_TASK_ID = '2401ec7346d84c60a8fa92c8c61f8320'
AUDIT_TASK_ID = '9ca982fb30924dbbabe6d5c53c59de27'
FIRST_ACCEPTANCE_SHA = '1fe7717dc0f87d4e01b77c9bd1af270778f0fd1b40a5a7c5866d0acbdeda4d28'
ORIGINAL_AUDIT_SHA = 'c2291c6bd7ea16dd76e7d90fd72e24e4fa5b16d6db88663b45a49a8fb25f1d8c'
FULL_AUDIT_SHA = '28397227c5dc3be566ce1dac381ff28055bb721b546b4a2e17aba181f68219bb'
CORRECTION_REL = 'evidence/audit-harness/correction-1.json'
FULL_DRIVER_REL = 'src/AuditWDyadicNumericGatesFullPrint.lean'
CORRECTION_FILES = {
    FULL_DRIVER_REL: '9a15aa8e1588d51d0c0b902cb2e3c679bcc218ea9302ee4f370c1f9280e38804',
    'audit_correction.py': '92d6b571944c964a8e62fb425d9ffd30fda7b8bd83cfa64e25cf829cfd453e10',
    'audit-correction-run.json': '24e0ef8be838cb64c243873b04ccb4960975d02dbe9769bfe9ab75ca2072242f',
    CORRECTION_REL: '8d80d37aee7ab3ffda77a4e83faac6ba318bc74a02505402563393281c192150',
}
# Populated only from the locally reviewed accepted C14 files. This fixed
# finite list deliberately does not discover files or chase a transitive DAG.
PRIOR_FILES = {
    'archive-metadata.json': '899c56932574453c0ef3dadd071b0593cb87c35aa453eed8b4c174ea0d56c371',
    'bind_sources.py': '11a598a9f98b552449e612f071974545392e8e3fbe3fe2b0f33cb029f904c0c1',
    'candidate-manifest.json': 'cc464f4418905d19593fe0b0f2e7a55ed002fd2ed511c82ed97de1a1ddbad38d',
    'direct-dependency-edges.json': 'b4783bbd8775affe30f5d8b12b50f5675c2e7226d4f1ee7d0f3521d64bd340ae',
    'evidence/P5OriginalWPhysicalDyadic.lean': '29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19',
    'evidence/attempt-history.json': 'a18a4a7a1a112479c3bbc50620569f8872180f63ececb1e00b4dffc76bbd5eb4',
    'evidence/binding-report.json': 'b6edb386d14228ba2fdbd1b29b8d2d73c9513b5102ba2ff43c349aee5a4b84e4',
    'evidence/dyadic-supplier/replay-result.json': '32b29e8be6091a828a174768b64d4512a33a20439ddad6e511f281016e77713c',
    'evidence/geometry-suppliers/P5OriginalPresievedOuterAtomArithmetic.accepted.lean': '4a34cb54250891f31495bc5d206500ee580c7c2e68d0d78ce43e8afe32114c70',
    'evidence/geometry-suppliers/P5OriginalWWholeAtomGeometry.accepted.lean': 'eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb',
    'evidence/geometry-suppliers/P5PresievedRoughGateMeshReserve.accepted.lean': 'a448d8bc7c28b875da608422153a79fbf1d2141a25d1f6b9ca0f2af7005a5c8c',
    'evidence/geometry-suppliers/c5-log-prime-bindings.json': '577ac9a66bcfe16eed354e50963ce5538e01273001f89e3e8434c7bcd41c17fe',
    'evidence/geometry-suppliers/c6-source-bindings.json': '8f4659652006b53d97b7fe207e7471cb9ae479c804e0f7a775604d41c9185a33',
    'evidence/geometry-suppliers/copied-local-evidence-manifest.json': 'b67e09f7270a74e7c50a53d5ed23a418a795eaafb663279496fb135f75df1153',
    'evidence/geometry-suppliers/geometry-accepted-checkpoint.json': 'af69e4c86ab6a3781a201081c9c41a05b608b27f8a9d66b3f6be0d891a3c7377',
    'evidence/geometry-suppliers/geometry-current-kernel.json': '021633976d042929be33ba0dd41e7ea3c195e25d775dcfc2f11aaa1881f83105',
    'evidence/geometry-suppliers/geometry-current-kernel.log': 'f6918b18297bdccf5555f4cdc6c4ea52360be48e6a51ee6855f4d4c2557e2364',
    'evidence/geometry-suppliers/geometry-resolver-binding.json': 'ef053bcfffec62c8cbe654e6751b34981e472336fdfafcba1d716de40ad91484',
    'evidence/geometry-suppliers/source-origin-measurements.json': 'e98bc4c1f45a35ab1d8368899fbe70ac8dc430a72c6dc9786c4bf32aea0c348e',
    'evidence/historical/ActualSmallRosser.runtime-use.json': 'f5be85e2f1b52c4aa1f3565da381f79e1fe4dd60370aeffb9da36b7c2ff6564f',
    'evidence/historical/SmallRoughAttachment.runtime-use.json': 'b1b36aa0bba3439fadbcdc3133c2ed4925757b92bdc55b26c0fdae17fd0af525',
    'evidence/historical/numeric-gates/receipt.json': '0d54822164163393d5f5be9460c790bca9b8b4c604ac55fcd17e435dfb866eb7',
    'evidence/prerequisites.json': '479e19a0b11ef623341fedc96f059f8f4bfaa55d70204f710b876c1b38e594d3',
    'evidence/prior-c13-archive-metadata.json': '64ab6660a8bd542e70541d5e2a1c0acd53bcdb20d9ca9b94e019b1a8cc677855',
    'evidence/prior-c13-binding-report.json': '9f213ac179295e99a99e5a132210667053a6da42c31108c120cdc3311050f73e',
    'evidence/prior-c13-copied-evidence-manifest.json': '4107557682a2ed4c67ce27e8e7362f0abec005184134defa827cdace79612495',
    'evidence/prior-c13-replay-receipts.json': 'c647ed8e928fe836e2d1a5010e8916c5dc7abecaa3e80ac8dea9879b41ccd68d',
    'evidence/prior-c13-replay-result.json': 'f933abb7ea6d2c70ae0967365736b1bdd3ecf0312968d214582f55e3b9170554',
    'evidence/prior-c13-restore-acceptance.json': 'e6b850a5bd18da6d2e2cae40de2f57c7b0ce85597c992adcebf34d3b03f9d536',
    'evidence/prior-c13-runtime-bindings.json': 'f3c37be27f78048f0a8a9f11ac5a33fdcf8f75426fb63c99fa07fcff1e82eb2c',
    'evidence/prior-c13-source-bindings.json': 'b8f23bbb6bbe0555eab2cbb9d3164a3c52193a0a932552e8d1596be3b3f17d81',
    'first-acceptance.json': '0c6bf31c1ec762263995806c8f182affe861eb49b40925ba12bdd1953fb1f28a',
    'logs/audit.log': 'e62e9a897592f783db078eed18ea2bc7d2fb2e713a30781875aeff1b2fb8d86c',
    'logs/compile.log': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    'logs/kernel.log': 'db1d043670d9a249f85997b4e2a25360eff8eb286f9c3a990d4bcdb2f917c311',
    'logs/resolution.log': '3c0c02a340c6fb1e9140d315dc18c4b28192d58e49215ab0e5d9d84acbd6855d',
    'replay-receipts.json': '3f4c5ada4543c242d2fd658e57f9f76ce3d69c4b6629436b09489d20d999d64a',
    'replay-result.json': '4c0d141f56030690357755edcfb5d24980b7c552c38642882eb8831a1ad1cc22',
    'replay.py': '96002bb201373063bb34a9b1928dd0002a898f89a6ab3ff8f25838405c81e823',
    'resolved-runtime-object-manifest.json': '84b8c1cd549926f1c1dc9537f72cc9e01d2c278a6dad214ac234eda70c8ee768',
    'resolved-source-object-manifest.json': 'd4cf7c35f224d5410a81c6a87c82b29432fb28e859b82edba707ce43c1a16d51',
    'restore-acceptance.json': '07ba1550478e471aba1e06fbedd0a3bac48177abc6001195773b6c09e306a2fa',
    'src/AuditWMeshNumericGates.lean': 'a1f69cc5952f7570799c51baebd03321f84123a7680d0928ed4426c6cf553229',
    'src/ImbalancedChen/P5OriginalWMeshNumericGates.lean': '244a9bef2c3b0d52afc4e4171b55e97c9be89e08041f2351ea3eaa0cfa9cea25',
    'src/ResolveWMeshNumericGatesImports.lean': '7530d7d22a70afe2de59e267cbbd8e5ef573b171bb4b54686b1fbf0a5cd86d19',
}
RUNTIME_ONLY = {
    'ImbalancedChen.ActualSmallRosser',
    'ImbalancedChen.SmallRoughAttachment',
    'ImbalancedChen.Part3DistributionTargets',
}
EVIDENCE_FIELDS = (
    'supplier_acceptance_evidence', 'historical_binding_evidence',
    'source_origin_evidence', 'historical_use_evidence',
    'prior_binding_manifest', 'prior_runtime_manifest',
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha_text(text):
    return hashlib.sha256(text.encode()).hexdigest()


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def relative(value):
    path = Path(value)
    assert not path.is_absolute() and '..' not in path.parts, value
    return path


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def copy_checked(source, target, digest):
    assert source.is_file() and sha(source) == digest, source
    assert target.is_relative_to(ROOT), target
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists() or target.is_symlink():
        assert target.is_file() and not target.is_symlink() and sha(target) == digest, target
    else:
        shutil.copyfile(source, target)
    assert sha(target) == digest and target.stat().st_size == source.stat().st_size
    return {'path': str(target.relative_to(ROOT)), 'source_path': str(source),
            'sha256': digest, 'bytes': target.stat().st_size}


def audit_sections(lines, stem):
    """Reject missing, duplicate, empty, nested or cross-matched blocks."""
    start, end = stem + '_BEGIN|', stem + '_END|'
    sections = {}
    active = None
    body = []
    for line in lines:
        if line.startswith(start):
            name = line.removeprefix(start)
            assert active is None and name not in sections, (stem, name)
            active, body = name, []
        elif line.startswith(end):
            name = line.removeprefix(end)
            assert active == name, (stem, active, name)
            text = '\n'.join(body)
            assert text.strip(), (stem, name, 'empty block')
            sections[name], active = text, None
        elif active is not None:
            assert not line.startswith(('AUDIT_TYPE_', 'AUDIT_VALUE_',
                                        'DIRECT_DEPENDENCIES_')), (stem, line)
            body.append(line)
    assert active is None, (stem, active, 'unterminated block')
    return sections


def axioms(body):
    return {part.strip().split('.{', 1)[0]
            for part in body.split(',') if part.strip()}


# Validate frozen input bytes before trusting any replay self-report. Replay
# leaves these metadata beside the input script; the successful binder copies
# them into ROOT below so archive restoration retains the exact inputs.
for rel, digest in INPUT_FILES.items():
    assert sha(INPUT / relative(rel)) == digest, rel
candidate = json.loads((INPUT / 'candidate-manifest.json').read_text())
assert candidate['module'] == MODULE and candidate['base_commit'] == BASE
assert candidate['public_theorems'] == [PUBLIC] and candidate['private_helpers'] == [PRIVATE]
assert candidate['new_definitions'] == 0
assert isinstance(candidate['source_attempt'], int) and candidate['source_attempt'] >= 1
assert candidate['new_original_formula_closures'] == candidate['new_S1_terminal_closures'] == 0
assert candidate['new_finite_coverage'] == 0
preservation = candidate['header_preservation']
assert preservation == json.loads((INPUT / 'header-binding.json').read_text())
assert preservation['status'] == 'PASS_BYTE_IDENTICAL_AFTER_REMOVING_ONLY_DYADIC_NUMERIC_CONJUNCT'
assert preservation['accepted_C14_header_sha256'] == preservation['recovered_header_sha256']
for rel in ['src/AuditWDyadicNumericGates.lean', 'src/ResolveWDyadicNumericGatesImports.lean']:
    assert sha(ROOT / rel) == INPUT_FILES[rel], rel

result = json.loads((ROOT / 'replay-result.json').read_text())
assert result['status'] == 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING'
assert result['module'] == MODULE and result['source_sha256'] == candidate['source_sha256']
assert result['prior_modules_recompiled'] == 0
assert result['source_attempts'] == candidate['source_attempt']
assert result['original_formula_closures'] == result['S1_terminal_closures'] == 0
assert result['new_finite_coverage'] == 0
receipts = json.loads((ROOT / 'replay-receipts.json').read_text())
assert len(receipts) == 4 and {r['gate'] for r in receipts} == {'compile', 'audit', 'resolution', 'kernel'}
for receipt in receipts:
    assert receipt['exit'] == 0
    assert receipt['log_sha256'] == sha(ROOT / 'logs' / (receipt['gate'] + '.log'))
commands = {row['gate']: row['command'] for row in receipts}
assert commands['compile'] == [
    '/opt/lean/bin/lean', '-DwarningAsError=true', '-o',
    str(ROOT / 'lib/ImbalancedChen' / (NAME + '.olean')), '-i',
    str(ROOT / 'lib/ImbalancedChen' / (NAME + '.ilean')),
    'ImbalancedChen/' + NAME + '.lean']
assert commands['audit'] == ['/opt/lean/bin/lean', '-DwarningAsError=true', 'AuditWDyadicNumericGates.lean']
assert commands['resolution'] == ['/opt/lean/bin/lean', '--deps', 'ResolveWDyadicNumericGatesImports.lean']
assert commands['kernel'] == ['/opt/lean/bin/leanchecker', '--verbose', MODULE]

# The original compile task remains immutable. Its audit established the
# axiom/edge data but its pretty-printer output was rejected as incomplete.
# A distinct task repaired only the printer budget; never substitute that
# task's receipt or log into the original four-receipt replay record.
assert sha(ROOT / 'first-acceptance.json') == FIRST_ACCEPTANCE_SHA
first_acceptance = json.loads((ROOT / 'first-acceptance.json').read_text())
assert first_acceptance['task_id'] == SOURCE_TASK_ID
assert first_acceptance['result'] == result and first_acceptance['receipts'] == receipts
assert candidate['source_attempt'] == result['source_attempts'] == 2
original_audit = (ROOT / 'logs/audit.log').read_text()
assert sha(ROOT / 'logs/audit.log') == ORIGINAL_AUDIT_SHA
assert original_audit.count('⋯') == 59
for rel, digest in CORRECTION_FILES.items():
    assert sha(ROOT / relative(rel)) == digest, rel
correction = json.loads((ROOT / CORRECTION_REL).read_text())
correction_run = json.loads((ROOT / 'audit-correction-run.json').read_text())
expected_correction = json.loads(json.dumps(correction_run))
expected_correction.update(task_id=AUDIT_TASK_ID, task_state=correction['task_state'])
expected_correction['receipt']['task_id'] = AUDIT_TASK_ID
assert correction == expected_correction
assert correction['status'] == 'PASS'
assert correction['source_task_id'] == SOURCE_TASK_ID
assert correction['task_id'] == correction['receipt']['task_id'] == AUDIT_TASK_ID != SOURCE_TASK_ID
assert correction['task_state']['task_id'] == AUDIT_TASK_ID
assert correction['task_state']['state'] == 'succeeded'
assert correction['task_state']['exit_code'] == correction['task_state']['cancel'] == 0
assert correction['task_state']['truncated'] == 0
assert correction['source_attempt'] == 2 and correction['audit_harness_corrections'] == 1
assert correction['proof_objects_recompiled'] == 0
assert correction['driver_path'] == FULL_DRIVER_REL
assert correction['driver_sha256'] == CORRECTION_FILES[FULL_DRIVER_REL]
assert correction['original_driver_sha256'] == INPUT_FILES['src/AuditWDyadicNumericGates.lean']
assert correction['original_audit_log_sha256'] == ORIGINAL_AUDIT_SHA
assert correction['audit_log_path'] == 'logs/audit-complete.log'
assert correction['receipt']['gate'] == 'audit' and correction['receipt']['exit'] == 0
assert correction['receipt']['command'] == [
    '/opt/lean/bin/lean', '-DwarningAsError=true', 'AuditWDyadicNumericGatesFullPrint.lean']
assert correction['receipt']['seconds'] >= 0
assert correction['receipt']['log_sha256'] == FULL_AUDIT_SHA == sha(ROOT / correction['audit_log_path'])
assert correction['audit_log_bytes'] == (ROOT / correction['audit_log_path']).stat().st_size
for field in ['original_acceptance_records_preserved', 'axioms_match_original',
              'direct_edges_match_original', 'generated_declarations_match_original']:
    assert correction[field] is True, field
identities = {key: result[key] for key in ['source_sha256', 'olean_sha256', 'ilean_sha256']}
assert {key: correction[key] for key in identities} == identities
assert correction['object_hashes_before'] == correction['object_hashes_after'] == identities
old_driver_text = (ROOT / 'src/AuditWDyadicNumericGates.lean').read_text()
assert old_driver_text.count('set_option pp.universes true\n') == 1
assert (ROOT / FULL_DRIVER_REL).read_text() == old_driver_text.replace(
    'set_option pp.universes true\n',
    'set_option pp.universes true\nset_option pp.maxSteps 1000000\n', 1)
preserved_path = ROOT / 'evidence/audit-harness/attempt-0/preserved-original-files.json'
assert sha(preserved_path) == correction['preserved_files_manifest_sha256']
preserved = json.loads(preserved_path.read_text())
assert preserved['status'] == 'PRINT_TRUNCATED_REJECTED_BY_BINDER'
assert preserved['source_task_id'] == SOURCE_TASK_ID and preserved['printer_elisions'] == 59
original_paths = {
    'src/AuditWDyadicNumericGates.lean', 'logs/audit.log', 'replay-receipts.json',
    'replay-result.json', 'first-acceptance.json', 'direct-dependency-edges.json',
}
assert len(preserved['files']) == 6
assert {row['original_path'] for row in preserved['files']} == original_paths
for row in preserved['files']:
    source = ROOT / relative(row['original_path'])
    frozen = ROOT / relative(row['frozen_path'])
    assert frozen == preserved_path.parent / source.name
    assert not frozen.is_symlink()
    assert sha(source) == sha(frozen) == row['sha256']
    assert source.stat().st_size == frozen.stat().st_size == row['bytes']

audit = (ROOT / correction['audit_log_path']).read_text()
assert correction['elision_count'] == 0
assert not any(token in audit for token in ['⋯', '…', '...']), 'Incomplete corrected audit output.'
lines = audit.splitlines()
types = audit_sections(lines, 'AUDIT_TYPE')
values = audit_sections(lines, 'AUDIT_VALUE')
dependencies = audit_sections(lines, 'DIRECT_DEPENDENCIES')
printed_axioms = re.findall(
    r"'([^']+)' (?:depends on axioms: \[([\s\S]*?)\]|does not depend on any axioms)", audit)
assert len(printed_axioms) == len({row[0] for row in printed_axioms})
assert len(result['axioms']) == len({row[0] for row in result['axioms']})
assert {name: axioms(body) for name, body in printed_axioms} == {
    name: axioms(body) for name, body in result['axioms']}
original_printed_axioms = re.findall(
    r"'([^']+)' (?:depends on axioms: \[([\s\S]*?)\]|does not depend on any axioms)", original_audit)
assert printed_axioms == original_printed_axioms
expected = {NS + PUBLIC, PRIVATE_PREFIX + PRIVATE}
generated = set(result['generated_internal_declarations'])
assert len(generated) == len(result['generated_internal_declarations'])
assert not generated & expected
assert all(name.startswith(PRIVATE_PREFIX) and '._proof_' in name for name in generated)
declarations = expected | generated
assert len(declarations) == correction['new_declarations']
assert declarations == set(types) == set(values) == set(dependencies) == {
    name for name, _ in printed_axioms}
for name, body in printed_axioms:
    assert axioms(body) <= {'propext', 'Classical.choice', 'Quot.sound'}, name
for name in declarations:
    for kind, body in [('type', types[name]), ('value', values[name])]:
        assert not any(token in body for token in ['⋯', '…', '...']), (kind, name, 'elided output')
        assert 'sorryAx' not in body, (kind, name)

edges = json.loads((ROOT / 'direct-dependency-edges.json').read_text())
assert edges == [line for line in lines if line.startswith('DIRECT_EDGE|')]
assert edges == [line for line in original_audit.splitlines() if line.startswith('DIRECT_EDGE|')]
assert len(edges) == result['direct_edges'] == correction['direct_edges'] == len(set(edges))
parsed_edges = [edge.split('|') for edge in edges]
assert all(len(edge) == 4 and edge[0] == 'DIRECT_EDGE' and edge[1] in {'type', 'value'}
           and edge[2] in declarations for edge in parsed_edges)
for name, block in dependencies.items():
    assert block.splitlines() == [line for line in edges if line.split('|')[2] == name]
for _, _, source_decl, target_decl in parsed_edges:
    if target_decl.startswith((PRIVATE_MODULE_PREFIX, NS)):
        assert target_decl in declarations, (source_decl, target_decl, 'unreviewed module-local dependency')
for target in [
    PRIVATE_PREFIX + PRIVATE,
    'ImbalancedChen.P5Z.OriginalWMeshNumericGates.exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates',
    'ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.numeric_downward',
    'ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.length_one_le',
]:
    assert 'DIRECT_EDGE|value|' + NS + PUBLIC + '|' + target in edges, target
for target in ['Nat.le_log2', 'Nat.le_floor', 'Nat.floor_le']:
    assert 'DIRECT_EDGE|value|' + PRIVATE_PREFIX + PRIVATE + '|' + target in edges, target
for target in [
    'ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.NumericGates',
    'ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.innerQuery',
    'ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates.betaEndpointFactors',
    'ImbalancedChen.P5Z.OriginalWActualSmoothWeight.smoothWeight',
    'ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.retainedRoughTest',
    'ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.indices',
    'ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.length',
]:
    assert 'DIRECT_EDGE|type|' + NS + PUBLIC + '|' + target in edges, target

old_source_path = PREVIOUS / 'resolved-source-object-manifest.json'
old_runtime_path = PREVIOUS / 'resolved-runtime-object-manifest.json'
assert sha(old_source_path) == SOURCE_BINDINGS and sha(old_runtime_path) == RUNTIME_BINDINGS
old_sources = json.loads(old_source_path.read_text())
old_runtime = json.loads(old_runtime_path.read_text())
assert len(old_sources) == len({row['module'] for row in old_sources}) == 29
assert len(old_runtime) == len({row['module'] for row in old_runtime}) == 32
assert all(row['source_object_binding'] is True for row in old_sources)
assert {row['module']: row for row in old_sources} == {
    row['module']: row for row in old_runtime if row['source_object_binding']}
unbound = [row for row in old_runtime if not row['source_object_binding']]
assert {row['module'] for row in unbound} == RUNTIME_ONLY
assert MODULE not in {row['module'] for row in old_runtime}
for rel, digest in PRIOR_FILES.items():
    assert sha(PREVIOUS / relative(rel)) == digest, rel
prior_restore = json.loads((PREVIOUS / 'restore-acceptance.json').read_text())
assert prior_restore['status'] == 'PASS'
assert {row['module']: row['sha256'] for row in prior_restore['restored_resolved_objects']} == {
    row['module']: row['object_sha256'] for row in old_runtime}
old_binding = json.loads((PREVIOUS / 'evidence/binding-report.json').read_text())
assert old_binding['source_binding_manifest_sha256'] == SOURCE_BINDINGS
assert old_binding['runtime_binding_manifest_sha256'] == RUNTIME_BINDINGS
assert old_binding['named_source_object_pairs_bound'] == 29
assert old_binding['named_runtime_objects_checked'] == 32

# Independently repeat the frozen original-header check. Only the exact new
# all-bank conjunct and the theorem's new name may be removed.
old_name = 'exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates'
old_text = (PREVIOUS / 'src/ImbalancedChen/P5OriginalWMeshNumericGates.lean').read_text()
new_source = ROOT / 'src/ImbalancedChen' / (NAME + '.lean')
assert sha(new_source) == candidate['source_sha256']
assert new_source.stat().st_size == candidate['source_bytes']
new_text = new_source.read_text()
assert len(new_text.splitlines()) == candidate['source_lines']
old_start, new_start = old_text.index('theorem ' + old_name), new_text.index('theorem ' + PUBLIC)
old_header = old_text[old_start:old_text.index(' := by\n', old_start)]
new_header = new_text[new_start:new_text.index(' := by\n', new_start)]
original_conjunct = '''              (U1011OriginalFifteenMediumNumericGates.sigma n eta)) ∧
      ∃ C : ℝ, 0 ≤ C ∧'''
extended_conjunct = '''              (U1011OriginalFifteenMediumNumericGates.sigma n eta) ∧
          ∀ k1 ∈ indices abc.1, ∀ k2 ∈ indices abc.2.1, ∀ k3 ∈ indices abc.2.2,
            U1011OriginalFifteenMediumNumericGates.NumericGates
              N x U (length k1) (length k2) (length k3)
              (U1011OriginalFifteenMediumNumericGates.sigma n eta)) ∧
      ∃ C : ℝ, 0 ≤ C ∧'''
assert new_header.count(extended_conjunct) == 1
recovered_header = new_header.replace(extended_conjunct, original_conjunct).replace(
    'theorem ' + PUBLIC, 'theorem ' + old_name, 1)
assert recovered_header == old_header
assert sha_text(old_text) == preservation['accepted_C14_source_sha256']
assert sha_text(old_header) == preservation['accepted_C14_header_sha256']
assert sha_text(recovered_header) == preservation['recovered_header_sha256']
assert sha_text(new_header) == preservation['new_public_header_sha256']

resolution = (ROOT / 'logs/resolution.log').read_text().splitlines()
expected_modules = {row['module'] for row in old_runtime} | {MODULE}
assert len(expected_modules) == 33
imports = [line.removeprefix('import ').strip() for line in
           (ROOT / 'src/ResolveWDyadicNumericGatesImports.lean').read_text().splitlines()
           if line.startswith('import ')]
assert len(imports) == len(set(imports)) == 33 and set(imports) == expected_modules
resolved_paths = [Path(line.strip()) for line in resolution
                  if '/ImbalancedChen/' in line and line.strip().endswith('.olean')]
assert len(resolved_paths) == 33
assert {'ImbalancedChen.' + path.stem for path in resolved_paths} == expected_modules


def resolved(name):
    paths = [path for path in resolved_paths if path.name == name + '.olean']
    assert len(paths) == 1
    assert paths[0] == ROOT / 'lib/ImbalancedChen' / (name + '.olean')
    return paths[0]


def object_fields(obj):
    return {'resolver_path': str(obj), 'resolved_path': str(obj.resolve()),
            'object_bytes': obj.stat().st_size, 'current_resolver_hash_matched': True}


new_object = resolved(NAME)
assert not new_object.is_symlink() and new_object.resolve().is_relative_to(ROOT)
assert not new_object.with_suffix('.ilean').is_symlink()
assert sha(new_object) == result['olean_sha256']
assert sha(new_object.with_suffix('.ilean')) == result['ilean_sha256']
for old in old_runtime:
    name = old['module'].split('.')[-1]
    obj = resolved(name)
    assert obj.is_symlink() and sha(obj) == old['object_sha256']
    assert sha(PREVIOUS / 'lib/ImbalancedChen' / (name + '.olean')) == old['object_sha256']
    assert obj.stat().st_size == old['object_bytes']
    if 'ilean_sha256' in old:
        assert sha(obj.with_suffix('.ilean')) == old['ilean_sha256']
    for field in EVIDENCE_FIELDS:
        if field in old:
            rel = str(relative(old[field]))
            assert rel in PRIOR_FILES, (old['module'], field, rel)
            if field + '_sha256' in old:
                assert PRIOR_FILES[rel] == old[field + '_sha256']
    if old['source_object_binding']:
        source = Path(old['source_path'])
        assert sha(source) == old['source_sha256'] and blob(source) == old['source_git_blob']
    else:
        assert 'source_path' not in old and 'source_sha256' not in old

# All validation above is read-only. Freeze the exact inputs and accepted
# prior evidence after successful checks; never re-open historical archives.
evidence = ROOT / 'evidence'
prior = evidence / 'prior-c14'
copied = []
for rel, digest in INPUT_FILES.items():
    copied.append(copy_checked(INPUT / rel, ROOT / rel, digest))
for rel, digest in CORRECTION_FILES.items():
    copied.append(copy_checked(ROOT / rel, ROOT / rel, digest))
for row in preserved['files']:
    copied.append(copy_checked(ROOT / row['original_path'], ROOT / row['frozen_path'], row['sha256']))
copied.append(copy_checked(preserved_path, preserved_path, correction['preserved_files_manifest_sha256']))
for rel, digest in PRIOR_FILES.items():
    copied.append(copy_checked(PREVIOUS / rel, prior / rel, digest))
audit_rows = []
for name in sorted(declarations):
    audit_rows.append({
        'declaration': name, 'type_sha256': sha_text(types[name]),
        'type_utf8_bytes': len(types[name].encode()),
        'value_sha256': sha_text(values[name]), 'value_utf8_bytes': len(values[name].encode()),
        'axioms': sorted(axioms(dict(printed_axioms)[name])),
        'direct_type_edges': sum(edge[1] == 'type' and edge[2] == name for edge in parsed_edges),
        'direct_value_edges': sum(edge[1] == 'value' and edge[2] == name for edge in parsed_edges),
        'complete_type_value_blocks_checked': True,
        'audit_task_id': AUDIT_TASK_ID, 'audit_log_path': correction['audit_log_path'],
        'audit_log_sha256': FULL_AUDIT_SHA, 'driver_sha256': correction['driver_sha256'],
    })
write(evidence / 'declaration-audit-bindings.json', audit_rows)
rows = [{
    'module': MODULE, 'source_path': str(new_source), 'source_sha256': sha(new_source),
    'source_git_blob': blob(new_source), 'object_sha256': sha(new_object),
    'ilean_sha256': sha(new_object.with_suffix('.ilean')),
    'reused': False, 'source_object_binding': True, 'recompiled_existing': False,
    'declaration_audit_evidence': 'evidence/declaration-audit-bindings.json',
    'declaration_audit_evidence_sha256': sha(evidence / 'declaration-audit-bindings.json'),
    'audit_correction_evidence': CORRECTION_REL,
    'audit_correction_evidence_sha256': CORRECTION_FILES[CORRECTION_REL],
    'source_compile_task_id': SOURCE_TASK_ID, 'complete_audit_task_id': AUDIT_TASK_ID,
    'binding_basis': 'Exact actual-bank numeric adapter passed strict compile, resolution and independent kernel in the original source-attempt-2 task. Its initially truncated type/value printer output was rejected; a distinct audit-only task changed only pp.maxSteps and completed strict type/value, axiom and dependency checks against identical source/object hashes. Original replay records and truncated audit are preserved. The C14 public type is recovered byte-for-byte by deleting only the new bank conjunct and renaming the theorem.',
    **object_fields(new_object),
}]
for old in old_sources:
    name = old['module'].split('.')[-1]
    source = prior / 'bound-sources/ImbalancedChen' / (name + '.lean')
    copied.append(copy_checked(Path(old['source_path']), source, old['source_sha256']))
    row = dict(old)
    for field in EVIDENCE_FIELDS:
        if field in old:
            row[field] = str((prior / relative(old[field])).relative_to(ROOT))
    row.update(
        source_path=str(source), inherited_source_path=old['source_path'],
        reused=True, source_object_binding=True, recompiled_existing=False,
        historical_binding_basis=old['binding_basis'],
        binding_basis='Exact accepted C14 finite named source/object binding; unchanged source bytes and current resolved object bytes remeasured. The complete prior row, finite historical evidence and exact source bytes are frozen locally.',
        prior_binding_manifest='evidence/prior-c14/resolved-source-object-manifest.json',
        prior_binding_manifest_sha256=SOURCE_BINDINGS, prior_binding_commit=BASE,
        inherited_c14_object_hash_matched=True, historical_kernel_replayed_this_turn=False,
        classification_this_turn='REUSED_ACCEPTED', **object_fields(resolved(name)))
    if 'previously_unverified_supplier_compiled_this_turn' in row:
        assert row['previously_unverified_supplier_compiled_this_turn'] is False
    rows.append(row)
assert len(rows) == len({row['module'] for row in rows}) == 30
write(ROOT / 'resolved-source-object-manifest.json', rows)

runtime = list(rows)
for old in unbound:
    row = dict(old)
    for field in EVIDENCE_FIELDS:
        if field in old:
            row[field] = str((prior / relative(old[field])).relative_to(ROOT))
    row.update(
        reused=True, source_object_binding=False, recompiled_existing=False,
        historical_kernel_replayed_this_turn=False, inherited_c14_object_hash_matched=True,
        prior_runtime_manifest='evidence/prior-c14/resolved-runtime-object-manifest.json',
        prior_runtime_manifest_sha256=RUNTIME_BINDINGS, prior_binding_commit=BASE,
        historical_binding_basis=old['binding_basis'],
        binding_basis='Exact inherited C14 runtime object and its retained provenance limits; no historical compile-source binding is asserted.',
        **object_fields(resolved(old['module'].split('.')[-1])))
    assert 'source_path' not in row and 'source_sha256' not in row
    runtime.append(row)
assert len(runtime) == 33 and {row['module'] for row in runtime} == expected_modules
assert {row['module'] for row in runtime if not row['source_object_binding']} == RUNTIME_ONLY
write(ROOT / 'resolved-runtime-object-manifest.json', runtime)
write(evidence / 'copied-evidence-manifest.json', copied)
validation_task_provenance = {}
for receipt in receipts:
    key = 'initial_audit_print' if receipt['gate'] == 'audit' else receipt['gate']
    validation_task_provenance[key] = {
        'task_id': SOURCE_TASK_ID, 'receipt_path': 'replay-receipts.json',
        'log_path': 'logs/' + receipt['gate'] + '.log',
        'log_sha256': receipt['log_sha256'], 'seconds': receipt['seconds'],
    }
    if receipt['gate'] == 'audit':
        validation_task_provenance[key]['status'] = 'PRINT_TRUNCATED_REJECTED_BY_BINDER'
validation_task_provenance['complete_audit_print'] = {
    'task_id': AUDIT_TASK_ID, 'receipt_path': CORRECTION_REL,
    'log_path': correction['audit_log_path'], 'log_sha256': FULL_AUDIT_SHA,
    'seconds': correction['receipt']['seconds'],
}
report = {
    'status': 'PASS_WITH_EXPLICIT_SOURCE_PROVENANCE_LIMITS', 'base_commit': BASE,
    'new_module': MODULE, 'new_public_declarations': len(candidate['public_theorems']),
    'new_private_helpers': len(candidate['private_helpers']),
    'new_generated_internal_declarations': len(generated), 'new_declarations_audited': len(declarations),
    'source_attempts': result['source_attempts'], 'audit_harness_corrections': 1,
    'proof_objects_recompiled_for_audit_correction': 0,
    'validation_task_provenance': validation_task_provenance,
    'original_acceptance_records_preserved': True,
    'original_audit_elisions': preserved['printer_elisions'], 'complete_audit_elisions': 0,
    'audit_correction_evidence_sha256': CORRECTION_FILES[CORRECTION_REL],
    'source_sha256': sha(new_source), 'source_git_blob': blob(new_source),
    'olean_sha256': result['olean_sha256'], 'ilean_sha256': result['ilean_sha256'],
    'candidate_manifest_sha256': INPUT_FILES['candidate-manifest.json'],
    'named_source_object_pairs_bound': len(rows), 'inherited_c14_bindings': len(old_sources),
    'added_historical_geometry_bindings': 0, 'named_runtime_objects_checked': len(runtime),
    'runtime_only_donors': sorted(RUNTIME_ONLY),
    'source_binding_manifest_sha256': sha(ROOT / 'resolved-source-object-manifest.json'),
    'runtime_binding_manifest_sha256': sha(ROOT / 'resolved-runtime-object-manifest.json'),
    'new_modules_compiled': 1, 'old_modules_recompiled': 0,
    'previously_unverified_supplier_modules_compiled': 0,
    'prior_c14_frozen_evidence_files': len(PRIOR_FILES), 'prior_c14_frozen_strong_sources': len(old_sources),
    'copied_evidence_manifest_sha256': sha(evidence / 'copied-evidence-manifest.json'),
    'declaration_audit_bindings_sha256': sha(evidence / 'declaration-audit-bindings.json'),
    'complete_type_value_audit_checked': True, 'module_local_dependency_closure_checked': True,
    'direct_edges': len(edges),
    'direct_edges_by_kind': {kind: sum(edge[1] == kind for edge in parsed_edges) for kind in ['type', 'value']},
    'actual_original_coefficient_identity_checked': True,
    'same_mesh_budget_threshold_and_actual_bank_numeric_output': True,
    'header_preservation': preservation,
    'full_production_transitive_dag_accepted': False,
    'historical_sources': 'All 29 accepted C14 source/object pairs retained with their finite evidence chain and exact source bytes; exactly one actual-bank numeric adapter added. ActualSmallRosser, SmallRoughAttachment and Part3DistributionTargets remain runtime-only. No historical donor is rebuilt, and no current unbound source is assigned retroactively to an old object.',
    'mathematical_axiom_or_external_input_added': False,
}
write(evidence / 'binding-report.json', report)
write(ROOT / 'binding-result.json', report)
print('FINITE_BINDING_AUDIT_PASS ' + json.dumps(report), flush=True)
