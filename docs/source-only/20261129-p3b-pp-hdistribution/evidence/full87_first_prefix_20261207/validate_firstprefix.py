"""Bounded, single-task validation; /tmp is not retained across P1 tasks."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
import traceback
import zipfile


def validate(cfg):
    w = Path(tempfile.mkdtemp(prefix='b-firstprefix-v2-20261207-', dir='/tmp'))
    for rel in ('src/ImbalancedChen', 'lib/ImbalancedChen', 'logs', 'evidence'):
        (w / rel).mkdir(parents=True)
    lean = Path('/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean')
    base = Path('/workspace/p1a-line-a-20261130/changed-parent-range-next/actual-tagged-coefficient-20261201-v3')
    digest = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
    base_path = (base / 'lean-path.txt').read_text().strip()
    target_names = {x['name'] for x in cfg['files']}
    def link_unchanged_project_cache(destination):
        count = 0
        for source in (base/'lib/ImbalancedChen').rglob('*'):
            if not source.is_file():
                continue
            relative = source.relative_to(base/'lib/ImbalancedChen')
            if relative.name.split('.')[0] in target_names:
                continue
            target = destination/'ImbalancedChen'/relative
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.exists() and not target.is_symlink():
                target.symlink_to(source.resolve())
                count += 1
        return count
    linked_project_files = link_unchanged_project_cache(w/'lib')
    search_path = [str(w / 'lib')] + base_path.split(':')
    env = dict(os.environ, LEAN_PATH=':'.join(search_path), B_PREFIX_AUDIT_DIR=str(w / 'evidence'))
    env['PATH'] = str(lean.parent) + ':' + env.get('PATH', '')
    result = {
        'schema': 'mainline-b-actual-firstprefix-v2', 'status': 'RUNNING',
        'workspace': str(w), 'base_b_commit': cfg['base_b_commit'],
        'accepted_a_commit': cfg['accepted_a_commit'], 'compared_a_commit': cfg['compared_a_commit'],
        'mathlib': cfg['mathlib'], 'scope': 'two original Full87 finite first-prefix suppliers',
        'whole_transitive_kernel_replay': False, 'full_project_fresh_build': False,
        'joint_b_upper_consumer_compiled': False, 'new_frozen_formula_closures': 0,
        'unchanged_project_files_linked': linked_project_files,
        'new_s1_root_closures': 0, 'new_numerical_coverage': 0, 'modules': [], 'phases': [],
    }
    (w / 'lean-path.txt').write_text(env['LEAN_PATH'] + '\n')
    (w / 'evidence/base-lean-path.txt').write_text(base_path + '\n')
    (w / 'evidence/base-VALIDATION_RESULTS.json').write_bytes((base / 'VALIDATION_RESULTS.json').read_bytes())
    (w / 'evidence/config.json').write_text(json.dumps({k:v for k,v in cfg.items() if k not in ('files','audit_b64','runner_b64')}, indent=2) + '\n')
    (w / 'validate_firstprefix.py').write_bytes(base64.b64decode(cfg['runner_b64']))
    (w / 'src/AuditFirstPrefix.lean').write_bytes(base64.b64decode(cfg['audit_b64']))
    def save():
        (w / 'VALIDATION_RESULTS.json').write_text(json.dumps(result, indent=2) + '\n')
    def phase(label, command, timeout=150, override_env=None):
        print('START ' + label, flush=True)
        log = w / 'logs' / (label + '.log')
        started = time.monotonic()
        timed_out = False
        with log.open('w') as out:
            try:
                proc = subprocess.run(command, cwd='/workspace', env=override_env or env,
                    stdout=out, stderr=subprocess.STDOUT, timeout=timeout)
                code = proc.returncode
            except subprocess.TimeoutExpired:
                code = 124
                timed_out = True
        row = {'label': label, 'command': command, 'exit_code': code, 'timeout': timed_out,
            'seconds': round(time.monotonic()-started,3), 'log': str(log.relative_to(w)),
            'log_sha256': digest(log),
            'all_children_peak_rss_kb_so_far': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
        result['phases'].append(row)
        save()
        print('PHASE_RESULT ' + json.dumps(row), flush=True)
        if code:
            print('FAIL_LOG_BEGIN ' + label, flush=True)
            print(log.read_text()[-35000:], flush=True)
            print('FAIL_LOG_END ' + label, flush=True)
            raise RuntimeError('Phase failed: ' + label)
        return row
    def resolve(name, paths=search_path):
        for directory in paths:
            obj = Path(directory) / (name.replace('.', '/') + '.olean')
            if obj.is_file():
                return {'module':name,'path':str(obj),'resolved':str(obj.resolve()),
                    'sha256':digest(obj),'size':obj.stat().st_size}
        raise FileNotFoundError(name)
    try:
        result['lean'] = subprocess.check_output([str(lean), '--version'], text=True).strip()
        verified = []
        for old in cfg['old_objects']:
            obj = Path(old['path'])
            assert obj.is_file() and digest(obj) == old['expected_sha256'], old['module']
            row = resolve('ImbalancedChen.' + old['module'])
            assert row['sha256'] == old['expected_sha256'], 'Wrong path precedence: ' + old['module']
            verified.append(row)
        result['old_objects_exact'] = verified
        save()
        for item in cfg['files']:
            name = item['name']
            source = w / 'src/ImbalancedChen' / (name+'.lean')
            source.write_bytes(base64.b64decode(item['b64']))
            assert digest(source) == item['sha256']
            assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', source.read_text())
            imports = re.findall(r'^import\s+([A-Za-z0-9_.]+)', source.read_text(), re.M)
            row = {'name':name, 'module':'ImbalancedChen.'+name,
                'source_file':str(source.relative_to(w)), 'source_sha256':digest(source),
                'source_git_blob':hashlib.sha1(b'blob '+str(source.stat().st_size).encode()+b'\0'+source.read_bytes()).hexdigest(),
                'direct_imports':[resolve(x) for x in imports], 'objects':[]}
            result['modules'].append(row)
            obj = w / 'lib/ImbalancedChen' / (name+'.olean')
            ilean = obj.with_suffix('.ilean')
            row['strict_compile'] = phase(name+'.strict', [str(lean), '-j2', '-R', str(w/'src'),
                '-DElab.async=false','-DwarningAsError=true','-DmaxRecDepth=100000','-DmaxHeartbeats=4000000',
                '-o',str(obj),'-i',str(ilean),str(source)], 180)
            for p in (obj,ilean):
                assert p.is_file() and not p.is_symlink()
                row['objects'].append({'file':str(p.relative_to(w)), 'sha256':digest(p), 'size':p.stat().st_size})
            row['kernel'] = phase(name+'.kernel', [str(lean.with_name('leanchecker')), '--verbose', row['module']], 180)
            assert row['direct_imports'] == [resolve(x) for x in imports]
            row['direct_imports_unchanged'] = True
            save()
        result['audit'] = phase('firstprefix-closure', [str(lean), '-j2','-R',str(w/'src'),
            '-DElab.async=false','-DwarningAsError=true','-DmaxRecDepth=100000',str(w/'src/AuditFirstPrefix.lean')], 300)
        closure = json.loads((w/'evidence/firstprefix-closure.json').read_text())
        assert not closure['unresolved']
        assert set(closure['axioms']) <= {'propext','Classical.choice','Quot.sound'}
        result['closure'] = closure
        inventory = [resolve(x) for x in closure['project_modules']]
        (w/'evidence/closure-project-objects.json').write_text(json.dumps(inventory, indent=2)+'\n')
        # Preserve only the five previously admitted frontier objects, not their entire base.
        for old in verified:
            dest = w/'accepted-frontier/lib'/Path(*old['module'].split('.')).with_suffix('.olean')
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(old['path'],dest)
            assert digest(dest) == old['sha256']
        result['status'] = 'PASS'
        save()
        # Test extracted real target objects while retaining the same explicit external A cache.
        stage = w/'stage.zip'
        with zipfile.ZipFile(stage,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
            for p in sorted((w/'lib').rglob('*')):
                if p.is_file() and not p.is_symlink(): z.write(p,str(p.relative_to(w)))
        restored = w/'restored'
        with zipfile.ZipFile(stage) as z:
            assert z.testzip() is None
            z.extractall(restored)
        link_unchanged_project_cache(restored/'lib')
        for item in result['modules']:
            for obj in item['objects']:
                p=restored/obj['file']
                assert not p.is_symlink() and digest(p)==obj['sha256']
        check=restored/'RestoreCheck.lean'
        check.write_text('import ImbalancedChen.P3BOriginalFull87TagPreservesFirst\n'
            '#print axioms ImbalancedChen.P3BOriginalFull87FirstPrefix.keep_singleton_iff_historicalFirstTests\n'
            '#print axioms ImbalancedChen.P3BOriginalFull87FirstPrefix.tag_preservesFirst\n')
        restored_env=dict(env,LEAN_PATH=':'.join([str(restored/'lib')]+base_path.split(':')))
        result['restore_import'] = phase('restore-import',[str(lean),'-j2','-R',str(restored),
            '-DElab.async=false','-DwarningAsError=true',str(check)],150,restored_env)
        result['restored_targets_real_files'] = True
        (w/'evidence/RestoreCheck.lean').write_bytes(check.read_bytes())
    except Exception as exc:
        result['status']='FAILED'
        result['error']=repr(exc)
        result['traceback']=traceback.format_exc()
        print('VALIDATION_FAILURE '+result['traceback'],flush=True)
    save()
    payload=[]
    for directory in ('src','lib','logs','evidence','accepted-frontier'):
        if (w/directory).exists():
            payload.extend(p for p in (w/directory).rglob('*') if p.is_file() and not p.is_symlink())
    payload.extend([w/'VALIDATION_RESULTS.json',w/'lean-path.txt',w/'validate_firstprefix.py'])
    manifest={'schema':1,'status':result['status'],'scope':result['scope'],
        'standalone_dependency_bundle':False,'external_base_lean_path':base_path,
        'payload':{str(p.relative_to(w)):{'sha256':digest(p),'size':p.stat().st_size} for p in sorted(payload)}}
    (w/'source-object-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    payload.append(w/'source-object-manifest.json')
    archive=w/'full87-firstprefix-20261207.zip'
    with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in sorted(payload): z.write(p,str(p.relative_to(w)))
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        for rel,expected in manifest['payload'].items():
            raw=z.read(rel)
            assert len(raw)==expected['size'] and hashlib.sha256(raw).hexdigest()==expected['sha256']
    encoded=base64.b64encode(archive.read_bytes()).decode()
    meta={'archive_name':archive.name,'archive_bytes':archive.stat().st_size,'archive_sha256':digest(archive),
        'base64_bytes':len(encoded),'member_count':len(payload),'status':result['status'],
        'zip_integrity':'PASS','all_payload_hashes':'PASS','whole_dependency_bundle':False}
    print('VALIDATION_SUMMARY '+json.dumps({k:v for k,v in result.items() if k not in ('closure','modules','traceback')}),flush=True)
    if 'closure' in result:
        print('CLOSURE_SUMMARY '+json.dumps({k:v for k,v in result['closure'].items() if k!='project_modules'}),flush=True)
    print('ARCHIVE_META '+json.dumps(meta),flush=True)
    assert len(encoded)<7000000,'Export would exceed task log cap'
    print('ARCHIVE_BASE64_BEGIN',flush=True)
    print(encoded,flush=True)
    print('ARCHIVE_BASE64_END',flush=True)
    return 0 if result['status']=='PASS' else 1

if __name__=='__main__':
    sys.exit(validate(json.loads(base64.b64decode(sys.argv[1]))))
