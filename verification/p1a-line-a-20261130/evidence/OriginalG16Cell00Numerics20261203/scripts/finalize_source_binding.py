from pathlib import Path
import gzip
import hashlib
import json
import re

ROOT = Path('/workspace/p1a-g16-cell00-20261203')
EVIDENCE = ROOT / 'evidence'
BASELINE = '4449681891f57b910991e79e55c356a65e6a301d'
OVERLAY = 'verification/p1a-line-a-20261130/sources/ImbalancedChen/'


def fp(path):
    b = Path(path).read_bytes()
    return {'path': str(path), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def main():
    audit = json.loads(gzip.decompress((EVIDENCE / 'collector-audit.json.gz').read_bytes()))
    inputs = json.loads((EVIDENCE / 'PROVENANCE_INPUTS.json').read_text())
    deps = json.loads(inputs['DirectDependencies']['content'])
    row_receipt = json.loads(inputs['RowCertificateReceipt']['content'])
    json_replay = json.loads((EVIDENCE / 'SOURCE_JSON_EQUIVALENCE.json').read_text())
    literal_audit = json.loads((EVIDENCE / 'LITERAL_SOURCE_AUDIT.json').read_text())
    assert literal_audit['status'] == 'PASS_EXTERNAL_LITERAL_SOURCE_AUDIT'
    assert audit['source_head'] == BASELINE and not audit['unexpected_axiom_reports']
    assert len(audit['module_objects']) == 7 and audit['project_declarations_used'] == 102
    bindings = []
    for item in audit['module_objects']:
        module = item['module']
        name = module.removeprefix('ImbalancedChen.')
        actual = fp(Path(item['selected_olean']).resolve())
        assert actual['sha256'] == item['object']['sha256'], module
        if item['status'] != 'UNRESOLVED':
            assert not item['errors']
            source = fp(item['source']['path'])
            assert source['sha256'] == item['source']['sha256'], module
            if name == 'P2OriginalSaving16JensenFloor':
                assert source['sha256'] == '3a8507f99833b276a12478f06b053061ecc4cdc49db7c56001affdf0047e7e66'
                assert source['git_blob_sha'] == 'ec8a1ac2127c94fcc436ff78dc16e54cfa4e92fe'
                publication = False
            else:
                assert name in ('P2OriginalSaving16ArchiveData', 'P2OriginalSaving16Cell00Numerics')
                publication = True
            basis = item['status']
            repository_path = OVERLAY + name + '.lean'
            evidence = 'collector-audit.json.gz'
        else:
            assert item['errors'] == ['MODULE_NOT_IN_PINNED_DONOR_SOURCE_CONTEXT']
            key = name.removeprefix('P2OriginalSaving19')
            pinned = inputs[key]
            source = fp(EVIDENCE / 'prior-sources' / (name + '.lean'))
            assert source['git_blob_sha'] == pinned['sha'], module
            repository_path = pinned['repository_path']
            publication = False
            if key in ('ArchiveSchema', 'RowNumerics'):
                old = deps[name]
                assert actual['sha256'] == old['observed_olean_sha256'], module
                assert source['sha256'] == old['observed_source_sha256'], module
                assert repository_path == old['repository_source'], module
                basis = 'REUSED_PINNED_ACCEPTED_DEPENDENCY_CONTEXT_OBJECT_AND_SOURCE'
                evidence = {'repository_path': inputs['DirectDependencies']['repository_path'],
                            'git_blob_sha': inputs['DirectDependencies']['sha'],
                            'scope': 'Old recorded dependency provenance; no fresh replay is claimed.'}
            elif key == 'RowCertificate':
                assert row_receipt['status'] == 'PASS'
                assert row_receipt['normal']['exit'] == row_receipt['kernel']['exit'] == 0
                assert actual['sha256'] == row_receipt['olean_sha256']
                assert source['sha256'] == row_receipt['key']['source_sha256']
                assert set(row_receipt['audits'][module + '.lu_sound']) <= {'propext', 'Classical.choice', 'Quot.sound'}
                basis = 'REUSED_ACCEPTED_NORMAL_KERNEL_RECEIPT_OBJECT_AND_SOURCE'
                evidence = {'repository_path': inputs['RowCertificateReceipt']['repository_path'],
                            'git_blob_sha': inputs['RowCertificateReceipt']['sha']}
            else:
                assert key == 'SourceJson'
                assert len(json_replay['records']) == 2
                assert all(r['exit_code'] == 0 for r in json_replay['records'])
                assert actual['sha256'] == json_replay['fresh_object_sha256']
                assert source['sha256'] == json_replay['fresh_source_sha256']
                assert all(r['object_sha256'] == actual['sha256'] for r in json_replay['records'])
                assert fp(json_replay['fresh_object'])['sha256'] == actual['sha256']
                basis = 'FRESH_PINNED_SOURCE_NORMAL_KERNEL_OBJECT_COPIED_BY_EXACT_HASH'
                evidence = 'SOURCE_JSON_EQUIVALENCE.json and SOURCE_JSON_SELECTION.json'
        bindings.append({'module': module, 'object': actual, 'source': source,
                         'basis': basis, 'evidence': evidence,
                         'repository_path': repository_path,
                         'repository_source_commit': None if publication else BASELINE,
                         'publication_required': publication, 'status': 'MATCHED'})
    by_module = {b['module']: b for b in bindings}
    roots = []
    for root in audit['roots']:
        assert root['standard_axioms_checked']
        assert not root['missing_project_constants'] and not root['project_axiom_declarations']
        assert all(by_module[m]['status'] == 'MATCHED' for m in root['modules'])
        roots.append({'root': root['root'], 'modules': root['modules'],
                      'type_reachable_count': len(root['type_reachable_project_constants']),
                      'value_reachable_count': len(root['value_reachable_project_constants']),
                      'standard_axioms_checked': True,
                      'unresolved_modules': [], 'status': 'CURRENT_LITERAL_ROOT_SOURCE_BOUND'})
    numeric_source = next(b['source'] for b in bindings if b['module'].endswith('Cell00Numerics'))
    assert numeric_source['sha256'] == literal_audit['inputs']['lean_source']['sha256']
    assert numeric_source['sha256'] == '98b84a3252fd1716cffa6be5b5c38a0fccb2156db161b41ed43315d4415e42d7'
    for name in ('P2OriginalSaving16ArchiveData', 'P2OriginalSaving16Cell00Numerics'):
        source = (ROOT / 'src/ImbalancedChen' / (name + '.lean')).read_text()
        assert re.search(r'\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b', source, re.M) is None
    result = {'schema': 'original-g16-cell00-final-source-binding-v1',
              'source_baseline': BASELINE, 'status': 'ALL_ACTUAL_LITERAL_ROOT_SOURCES_MATCHED',
              'initial_collector_status': audit['status'],
              'explanation': 'The initial donor manifest omitted four used modules. This report resolves them with the separately pinned original G19 dependency context, its accepted LU receipt, and an exact newly replayed SourceJson replacement. The original collector report is retained unchanged.',
              'bindings': bindings, 'roots': roots, 'module_count': 7,
              'project_declaration_count': 102, 'unresolved_modules': [],
              'original_json_kernel_binding': 'OPEN',
              'original_archive_end_to_end_coverage': 0,
              'kernel_literal_numeric_rows': 8,
              'external_exact_field_provenance': 'PASS',
              'actual_integral_lower_bound_rows': 0,
              'new_closed_original_formulas': 0, 'new_closed_stage_one_formulas': 0,
              'fresh_whole_branch_build': False}
    (EVIDENCE / 'FINAL_SOURCE_BINDING.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({k: result[k] for k in ('status', 'module_count', 'project_declaration_count', 'unresolved_modules', 'kernel_literal_numeric_rows', 'original_json_kernel_binding')}, ensure_ascii=False))


if __name__ == '__main__':
    main()
