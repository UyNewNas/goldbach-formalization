"""Restore only missing accepted G16 geometry objects, then check the exact bridge.

Run on P1 in a new directory. Existing sources and caches remain read-only.
Old proofs are restored from hash-pinned accepted sources, not counted as new work.
"""
from pathlib import Path
import base64
import hashlib
import json
import os
import shutil
import subprocess
import time

ROOT = Path('/workspace/p1a-g16-integral-20261202')
BASE = Path('/workspace/p1a-s1-upper-20261202')
DONOR = Path('/workspace/p1a-line-a-20261130/fourteen-tuple-prepared/P2OriginalFourteenSignedTrimPayment-attempt-00001/INPUT_PINS.json')
HEAD = 'ffa1886656a1bd9f47dde64fdddccabf60fbe898'
ATLAS = 'ImbalancedChen.P2OriginalSaving16FourteenPhysicalAtlas'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def fp(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': sha(data), 'git_blob_sha': blob(data)}

def prepare():
    assert not (ROOT/'CONTEXT.json').exists(), 'Do not overwrite an existing run'
    for rel in ['src/ImbalancedChen', 'lib/ImbalancedChen', 'logs', 'prior-receipts']:
        (ROOT/rel).mkdir(parents=True, exist_ok=True)
    dbytes = DONOR.read_bytes()
    assert sha(dbytes) == '116b2dabb2c5a19c92a322eec5724041785b94a1ddca5db2570023f06b703d6e'
    donor = json.loads(dbytes)['source_context']
    order, seen, manifest = [], set(), []
    def visit(module):
        if module in seen:
            return
        seen.add(module)
        old = donor[module]
        for dep in old['imports']:
            visit(dep)
        if not (BASE/'lib'/Path(module.replace('.', '/')+'.olean')).is_file():
            order.append(module)
    visit(ATLAS)
    assert len(order) == 15, order
    new_modules = ['ImbalancedChen.P2OriginalSaving16Full87SourceBinding',
                   'ImbalancedChen.P2OriginalSaving16CellOwnership',
                   'ImbalancedChen.P2OriginalSaving16Full87Integral']
    for obj in (BASE/'lib').rglob('*'):
        if obj.is_file():
            dest = ROOT/'lib'/obj.relative_to(BASE/'lib')
            dest.parent.mkdir(parents=True, exist_ok=True)
            assert not dest.exists()
            dest.symlink_to(obj.resolve())
    for module in order:
        old = donor[module]
        src = Path(old['source']['path'])
        data = src.read_bytes()
        assert len(data) == old['source']['bytes'] and sha(data) == old['source']['sha256']
        dst = ROOT/'src'/Path(module.replace('.', '/')+'.lean')
        dst.write_bytes(data)
        oldobj = old['objects'][0]['fingerprint']
        assert not Path(oldobj['path']).is_file(), 'Existing accepted object should be reused'
        receipt_path = Path(oldobj['path']).parents[4]/'VALIDATION_RESULTS.json'
        receipt_bytes = receipt_path.read_bytes()
        receipt = json.loads(receipt_bytes)
        assert receipt['status'] == 'PASS_ISOLATED_NORMAL_KERNEL_FULL_OWNED'
        assert receipt['source']['sha256'] == sha(data)
        assert all(receipt[p]['exit_code'] == 0 for p in ['normal', 'kernel', 'audit'])
        assert set(receipt['axioms']) <= {'Classical.choice', 'propext', 'Quot.sound'}
        (ROOT/'prior-receipts'/(module.split('.')[-1]+'.json')).write_bytes(receipt_bytes)
        manifest.append({'module': module, 'kind': 'RESTORE_MISSING_ACCEPTED_OBJECT',
                         'source': fp(dst), 'donor_source': old['source'],
                         'prior_object': oldobj, 'prior_receipt': fp(receipt_path),
                         'prior_normal_seconds': receipt['normal']['wall_seconds'],
                         'prior_kernel_seconds': receipt['kernel']['wall_seconds']})
    payload = json.loads((ROOT/'payload.json').read_text())
    for module, data, expected, kind in [
        (new_modules[0], Path('/workspace/blue-member-build/ImbalancedChen/P2OriginalSaving16Full87SourceBinding.lean').read_bytes(),
         '912ccaa0086ae664a534ae7e9e2ae99d07026093029d4415b1f6d92939e24e86', 'ORIGINAL_SOURCE_BINDING_FIRST_ACCEPTANCE'),
        (new_modules[1], base64.b64decode(payload['ownership']),
         '40dcfbc5306607d2a7d5977356ae7f84d104a86b28d2f7302d0fdedbc14890c4', 'RESTORE_MISSING_ACCEPTED_OBJECT'),
        (new_modules[2], base64.b64decode(payload['candidate']),
         '8dff8a91693096a856d4e24d1745604db142c3b71188473bf1c41869d68f9b27', 'NEW_EXACT_ORIGINAL_INTEGRAL_BRIDGE')]:
        assert sha(data) == expected, module
        dst = ROOT/'src'/Path(module.replace('.', '/')+'.lean')
        dst.write_bytes(data)
        manifest.append({'module': module, 'kind': kind, 'source': fp(dst)})
    context = json.loads((BASE/'CONTEXT.json').read_text())
    context.update(source_head=HEAD, parent_cache_context=str(BASE/'CONTEXT.json'),
                   fresh_whole_branch_build=False, restoration_reason='Accepted geometry objects absent; exact accepted sources preserved.',
                   donor_manifest=fp(DONOR), LEAN_PATH=[str(ROOT/'lib'), *context['LEAN_PATH']])
    (ROOT/'CONTEXT.json').write_text(json.dumps(context, indent=2)+'\n')
    (ROOT/'build-manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print(json.dumps({'event': 'prepared', 'restored_geometry_modules': len(order),
                      'total_targets': len(manifest), 'disk_free_bytes': shutil.disk_usage(ROOT).free}), flush=True)
    return context, manifest

def run(context, manifest):
    env = os.environ.copy()
    env['LEAN_PATH'] = ':'.join(context['LEAN_PATH'])
    for row in manifest:
        module = row['module']
        src = Path(row['source']['path'])
        assert fp(src) == row['source']
        output = ROOT/'lib'/Path(module.replace('.', '/')+'.olean')
        assert not output.exists() and not output.is_symlink()
        normal = [context['lean'], '-DmaxRecDepth=100000', '-DmaxHeartbeats=4000000', '-DmaxErrors=5']
        if row['kind'] in ['ORIGINAL_SOURCE_BINDING_FIRST_ACCEPTANCE', 'NEW_EXACT_ORIGINAL_INTEGRAL_BRIDGE']:
            normal.append('-DwarningAsError=true')
        normal += ['-o', str(output), str(src.relative_to(ROOT/'src'))]
        phases = [('normal', normal), ('kernel', [context['checker'], '--verbose', module])]
        result = {'module': module, 'kind': row['kind'], 'source': row['source'],
                  'source_baseline': HEAD, 'fresh_whole_branch_build': False}
        for phase, command in phases:
            prior = row.get('prior_'+phase+'_seconds', 90)
            timeout = min(650, max(240, int(prior*2+90)))
            log = ROOT/'logs'/(module.split('.')[-1]+'.'+phase+'.log')
            print(json.dumps({'event': 'start', 'module': module, 'phase': phase, 'timeout_seconds': timeout}), flush=True)
            start = time.monotonic()
            with log.open('wb') as stream:
                try:
                    p = subprocess.run(command, cwd=ROOT/'src', env=env, stdout=stream,
                                       stderr=subprocess.STDOUT, timeout=timeout)
                    code = p.returncode
                except subprocess.TimeoutExpired:
                    code = 124
            result[phase] = {'command': command, 'exit_code': code,
                             'seconds': time.monotonic()-start, 'log': fp(log)}
            if output.is_file():
                result['object'] = fp(output)
            (ROOT/(module.split('.')[-1]+'.validation.json')).write_text(json.dumps(result, indent=2)+'\n')
            print(json.dumps({'event': 'finish', 'module': module, 'phase': phase,
                              'exit_code': code, 'seconds': result[phase]['seconds'],
                              'diagnostics': log.read_text()[-16000:] if code else ''}), flush=True)
            if code:
                raise SystemExit(code if code > 0 else 1)
        if 'prior_object' in row:
            result['matches_prior_object_sha256'] = result['object']['sha256'] == row['prior_object']['sha256']
        (ROOT/(module.split('.')[-1]+'.validation.json')).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'event': 'all_targets_passed', 'targets': len(manifest)}), flush=True)

if __name__ == '__main__':
    run(*prepare())
