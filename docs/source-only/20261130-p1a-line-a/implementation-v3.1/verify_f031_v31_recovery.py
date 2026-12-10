#!/usr/bin/env python3
"""Read-only F031 V3.1 recovery preflight; never grants production acceptance."""
import argparse
import hashlib
import json
import tempfile
from pathlib import Path

PINS = {
    'F031_V3_DATA_MANIFEST.json': '6e2398804e203a0b37549d551c45f84589245b53',
    'F031_V3_1_IMPLEMENTATION_CONTRACT.json': '4dc6e6a7984e0160b2295a9875aa36f6f3b1c776',
    'implementation-v3.1/V31_RECOVERY_INPUT_LOCK.json': '2c9ae4c0502d4364ff2e6627f21001ac4c8a2db2',
    'implementation-v3.1/HISTORICAL_PREFIX_RECEIPT_INDEX.json': '7e9b007ada5669d639c6b870cbf4114537497279',
    'implementation-v3.1/DESIGN_DRAFT_RESUME_MANIFEST.json': '7842349b74bdf8cfe2dc2551f0bfb88cda10c0e2',
}
D = 'implementation-v3.1/'
DRAFT_PINS = {
    'ProviderCatalog': '3ae16f558e52f01ae840020609eda6f59098093c',
    'HistoricalTileBinding': 'af1b517f42dd4c05ca3623ed3726039bb90b9cfa',
    'Historical72Adapter': '61425796e8a8d19595d453866bf115e78394919c',
    'QueryIntegralProvider': '528436bdd6a9654a881e20a1179d83ef92f75360',
    'PointPrefixProvider': '11b316dab62ac68810b78d9d3f29e0fa7cf1e38e',
    'PrefixLocalAdvance': 'af2734c996dad35093967f66b33aa733970f5c70',
    'RootAssembly': 'f930789262f73ca751d80d8518cdeca1239f8b38',
    'SourceBinding': '309a7121158a72d780f78f0ff9ef85ed6daabfb0',
    'Block443SourceSumPilot': '5924e3f668c8aa9d82a7752cba5a26454a5d509f',
}

def git_blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()

def digest(path):
    h = hashlib.sha256()
    size = 0
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
            size += len(chunk)
    return h.hexdigest(), size

def file_check(path, sha, size=None):
    row = {'path': str(path), 'expected_sha256': sha}
    try:
        actual, n = digest(path)
        row.update(actual_sha256=actual, bytes=n)
        row['status'] = 'MATCH' if actual == sha and (size is None or size == n) else 'MISMATCH'
    except OSError as e:
        row.update(status='UNAVAILABLE', error=str(e))
    return row

def pinned_json(path, pin):
    b = path.read_bytes()
    actual = git_blob(b)
    if actual != pin:
        raise ValueError(f'Git blob mismatch: {path}: {actual} != {pin}')
    return json.loads(b)

def preflight(workspace, design_root, historical_libs):
    report = {'status': 'BLOCKED', 'production_allowed': False,
              'semantic_coverage': 'NOT_RUN', 'new_proof_credit': 0,
              'manifest_errors': [], 'files': [], 'historical': [], 'missing_receipts': []}
    data = {}
    for name, pin in PINS.items():
        try:
            data[name] = pinned_json(design_root / name, pin)
        except (OSError, ValueError) as e:
            report['manifest_errors'].append(str(e))
    if report['manifest_errors']:
        return report
    for name, meta in data['F031_V3_DATA_MANIFEST.json'].items():
        report['files'].append(file_check(workspace / name, meta['sha256'], meta['bytes']))
    for e in data[D + 'V31_RECOVERY_INPUT_LOCK.json']['accepted_files']:
        report['files'].append(file_check(workspace / e['path'], e['sha256']))
    anchors = {
        'P2OriginalCompactPrimitive2DCheckedRows': 'a0fc058493a2c9b6626bd6e33b360e880021d5f73b78fd66c232e42b655c67fb',
        'P2OriginalCompactPrimitive2DFast': '75c1eec807be510a5671d42693252cde458b4f43f5221ddb7db0490f9bf8a340',
        'P4AOriginalCompactConcretePartition': '3b9173403bb73bdfb73772c7ee47465b82d0471d6a4f1874b0be556c4ba6c00a',
    }
    for module, sha in anchors.items():
        report['files'].append(file_check(workspace / 'design-probes/lib/ImbalancedChen' / (module + '.olean'), sha))
    history = data[D + 'HISTORICAL_PREFIX_RECEIPT_INDEX.json']
    blocks = {b['module']: b for b in history['blocks']}
    for i in range(72):
        mod = f'Block{i:04d}'
        b = blocks.get(mod)
        if not b or not b.get('object_sha256') or not (b.get('strict') and b.get('kernel')):
            report['missing_receipts'].append(mod)
            continue
        candidates = [p / (mod + '.olean') for p in historical_libs if (p / (mod + '.olean')).is_file()]
        checks = [file_check(p, b['object_sha256']) for p in candidates]
        report['historical'].append({'module': mod, 'candidates': checks,
            'status': 'MATCH' if checks and all(c['status'] == 'MATCH' for c in checks) else 'BLOCKED'})
    report['drafts'] = []
    for module, pin in DRAFT_PINS.items():
        p = design_root / D / (module + '_DESIGN_DRAFT.lean')
        try:
            b = p.read_bytes()
            actual = git_blob(b)
            report['drafts'].append({'module': module, 'path': str(p),
                'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b),
                'actual_blob': actual, 'expected_blob': pin,
                'status': 'MATCH_UNCOMPILED' if actual == pin else 'MISMATCH'})
        except OSError as ex:
            report['drafts'].append({'module': module, 'status': 'UNAVAILABLE', 'error': str(ex)})
    if (all(x['status'] == 'MATCH' for x in report['files']) and not report['missing_receipts']
        and len(report['historical']) == 72 and all(x['status'] == 'MATCH' for x in report['historical'])
        and all(x['status'] == 'MATCH_UNCOMPILED' for x in report['drafts'])):
        report['status'] = 'INPUT_PREFLIGHT_PASS_NOT_DESIGN_VALIDATION'
    return report

def self_test():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / 'x'
        p.write_bytes(b'abc')
        assert file_check(p, 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad', 3)['status'] == 'MATCH'
        assert file_check(p, '0' * 64)['status'] == 'MISMATCH'
        assert file_check(p, digest(p)[0], 4)['status'] == 'MISMATCH'
        assert file_check(p.with_name('missing'), '0' * 64)['status'] == 'UNAVAILABLE'
        assert git_blob(b'abc') == 'f2ba8f84ab5c1bce84a7b441cb1959cfc7093b7f'
        r = preflight(Path(tmp), Path(tmp), [])
        assert r['status'] == 'BLOCKED' and not r['production_allowed'] and len(r['manifest_errors']) == len(PINS)
    print('SELF_TEST_PASS: correct hash, wrong hash, wrong size, missing file, missing manifest; no proof credit')

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--workspace', type=Path, default=Path('/workspace/f031-atomic-blueprint-20261210'))
    ap.add_argument('--design-root', type=Path, help='Pinned GitHub design checkout directory (parent of implementation-v3.1)')
    ap.add_argument('--historical-lib', type=Path, action='append', default=[])
    ap.add_argument('--self-test', action='store_true')
    a = ap.parse_args()
    if a.self_test:
        self_test()
        return 0
    if a.design_root is None:
        ap.error('--design-root is required')
    report = preflight(a.workspace, a.design_root, a.historical_lib)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if report['status'] == 'INPUT_PREFLIGHT_PASS_NOT_DESIGN_VALIDATION' else 2

if __name__ == '__main__':
    raise SystemExit(main())
