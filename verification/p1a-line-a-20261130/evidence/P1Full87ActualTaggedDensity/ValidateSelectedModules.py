import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


def validate(data):
    root = Path('/workspace/p1a-line-a-20261130/changed-parent-range-next')
    base = root / data.get('base_overlay', 'actual-joint-density-20261201-v1')
    target = root / data['overlay']
    lean = Path('/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean')
    checker = lean.with_name('leanchecker')
    files = data['files']
    outputs = {item['module'] for item in files}
    digest = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
    for directory in ['src', 'lib', 'logs']:
        (target / directory).mkdir(parents=True, exist_ok=True)
    link_count = 0
    for path in (base / 'lib').rglob('*'):
        if not path.is_file():
            continue
        rel = path.relative_to(base / 'lib')
        module = '.'.join(rel.parts).split('.olean')[0].split('.ilean')[0]
        if any(str(rel).startswith(name.replace('.', '/') + '.') for name in outputs):
            continue
        dest = target / 'lib' / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists() and not dest.is_symlink():
            dest.symlink_to(path.resolve())
        link_count += 1
    for item in files:
        rel = Path(*item['module'].split('.')).with_suffix('.lean')
        item['source_path'] = str(target / 'src' / rel)
        path = Path(item['source_path'])
        path.parent.mkdir(parents=True, exist_ok=True)
        payload = base64.b64decode(item.pop('content_base64'))
        assert hashlib.sha256(payload).hexdigest() == item['source_sha256']
        path.write_bytes(payload)
        item['imports'] = re.findall(r'^import\s+([A-Za-z0-9_.]+)', payload.decode(), re.M)
        obj = target / 'lib' / rel.with_suffix('.olean')
        assert not obj.is_symlink(), 'Output must not point to a shared object'
    search_path = [str(target / 'lib')] + (root / 'lean-path.txt').read_text().strip().split(':')[1:]
    (target / 'lean-path.txt').write_text(':'.join(search_path) + '\n')
    env = os.environ.copy()
    env['LEAN_PATH'] = ':'.join(search_path)
    env['PATH'] = str(lean.parent) + ':' + env.get('PATH', '')
    result = {
        'schema': 'p1a-actual-full87-tagged-validation-v1',
        'base_commit': data['base_commit'],
        'overlay': str(target),
        'lean': subprocess.check_output([str(lean), '--version'], text=True).strip(),
        'mathlib': 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1',
        'linked_dependency_files': link_count,
        'fresh_branch_build': False,
        'new_locked_formulas_closed': 0,
        'new_g19_rows': 0,
        'modules': [],
        'status': 'RUNNING',
    }

    def save():
        (target / 'VALIDATION_RESULTS.json').write_text(json.dumps(result, indent=2) + '\n')

    def run(label, command):
        print('START ' + label, flush=True)
        log = target / 'logs' / (label + '.log')
        started = time.monotonic()
        timeout = False
        with log.open('w') as stream:
            try:
                proc = subprocess.run(command, cwd=target / 'src', env=env, stdout=stream,
                                      stderr=subprocess.STDOUT, timeout=data.get('phase_timeout', 420))
                exit_code = proc.returncode
            except subprocess.TimeoutExpired:
                exit_code = 124
                timeout = True
        record = {'command': command, 'exit_code': exit_code, 'timeout': timeout,
                  'seconds': round(time.monotonic() - started, 3), 'log_path': str(log),
                  'log_sha256': digest(log)}
        print('RESULT ' + label + ' ' + json.dumps(record), flush=True)
        if exit_code:
            print(log.read_text(), flush=True)
        return record

    def resolve_import(name):
        for directory in search_path:
            candidate = Path(directory) / Path(*name.split('.')).with_suffix('.olean')
            if candidate.exists():
                return {'path': str(candidate.resolve()), 'sha256': digest(candidate)}
        raise FileNotFoundError('Missing direct import: ' + name)

    for item in files:
        rec = {k: v for k, v in item.items() if k != 'content_base64'}
        result['modules'].append(rec)
        try:
            rec['direct_imports'] = {name: resolve_import(name) for name in item['imports']}
        except FileNotFoundError as exc:
            rec['failure'] = str(exc)
            result['status'] = 'MISSING_DEPENDENCY'
            save()
            print('VALIDATION_RESULT ' + json.dumps(result), flush=True)
            return 1
        obj = target / 'lib' / Path(*item['module'].split('.')).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        label = item['module'].split('.')[-1]
        reuse_path = data.get('reuse_receipts', {}).get(item['module'])
        if reuse_path:
            prior_result = json.loads(Path(reuse_path).read_text())
            prior = next(m for m in prior_result['modules'] if m['module'] == item['module'])
            assert prior['source_sha256'] == item['source_sha256'], 'Reused source changed'
            assert prior['normal']['exit_code'] == 0 and prior['kernel']['exit_code'] == 0
            assert {n: v['sha256'] for n, v in prior['direct_imports'].items()} == {
                n: v['sha256'] for n, v in rec['direct_imports'].items()}, 'Reused dependency changed'
            previous_obj = Path(prior_result['overlay']) / 'lib' / Path(*item['module'].split('.')).with_suffix('.olean')
            assert digest(previous_obj) == prior['olean_sha256'], 'Reused object changed'
            for companion in previous_obj.parent.glob(previous_obj.stem + '.*'):
                assert companion.is_file()
                shutil.copy2(companion, obj.parent / companion.name)
            rec['normal'] = prior['normal']
            rec['kernel'] = prior['kernel']
            rec['olean_sha256'] = digest(obj)
            rec['reused_verified_output'] = {'receipt': reuse_path,
                'receipt_sha256': digest(reuse_path), 'source_path': prior['source_path'],
                'note': 'Source and direct dependency hashes unchanged; original successful normal/replay logs retained. Audited again in this combined target.'}
            rec['fresh_in_this_batch'] = False
            print('REUSE_VERIFIED ' + label, flush=True)
        else:
            rec['normal'] = run(label + '.normal', [str(lean), '-j2', '-DmaxRecDepth=100000',
                '-DmaxHeartbeats=4000000', '-o', str(obj), item['source_path']])
            if rec['normal']['exit_code']:
                result['status'] = 'COMPILE_FAILED'
                save()
                print('VALIDATION_RESULT ' + json.dumps(result), flush=True)
                return 1
            rec['olean_sha256'] = digest(obj)
            rec['kernel'] = run(label + '.kernel', [str(checker), '--verbose', item['module']])
            if rec['kernel']['exit_code']:
                result['status'] = 'REPLAY_FAILED'
                save()
                print('VALIDATION_RESULT ' + json.dumps(result), flush=True)
                return 1
            rec['fresh_in_this_batch'] = True
        rec['direct_imports_unchanged'] = rec['direct_imports'] == {
            name: resolve_import(name) for name in item['imports']}
        assert rec['direct_imports_unchanged']
        save()
    audit = target / 'src' / 'OwnedAudit.lean'
    audit.write_text(''.join('import ' + item['module'] + '\n' for item in files)
                     + '\n' + '\n'.join('#print axioms ' + decl
                     for item in files for decl in item['declarations']) + '\n')
    result['audit_source_sha256'] = digest(audit)
    result['audit'] = run('axioms', [str(lean), '-j1', str(audit)])
    log_text = Path(result['audit']['log_path']).read_text()
    blocks = re.findall(r'depends on axioms:\s*\[([^]]*)\]', log_text, re.S)
    names = sorted({name.strip() for block in blocks for name in block.split(',') if name.strip()})
    expected_count = sum(len(item['declarations']) for item in files)
    result['axioms'] = names
    result['audited_declarations'] = expected_count
    record_count = len(blocks) + len(re.findall(r'does not depend on any axioms', log_text))
    result['audit_record_count'] = record_count
    result['audit_forbidden_axioms'] = sorted(set(names) - {'propext', 'Classical.choice', 'Quot.sound'})
    passed = (result['audit']['exit_code'] == 0 and not result['audit_forbidden_axioms']
              and record_count == expected_count)
    result['status'] = 'PASS' if passed else 'AUDIT_FAILED'
    result['proof_state'] = 'DEPENDENCY_AUDITED' if passed else 'COMPILED'
    result['independent_kernel_replay'] = True
    save()
    print('AUDIT_LOG ' + json.dumps(log_text), flush=True)
    print('VALIDATION_RESULT ' + json.dumps(result), flush=True)
    return 0 if passed else 1


if __name__ == '__main__':
    sys.exit(validate(json.loads(sys.argv[1])))
