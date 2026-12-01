"""Complete the normal Lake gate after an outer job limit interrupted only that gate.

Every earlier compile, axiom and replay log, source snapshot and current object is
bound by hash; the original partial receipt remains untouched.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

previous_path = Path(sys.argv[1])
expected_digest, attempt = sys.argv[2:4]
D = Path('/workspace/p3b-actual-sw-verify-20261201-94790d4')
R = D / 'repo'
O = R / '.lake/build/lib/lean'
L = Path('/workspace/toolchains/lean-4.33.0-rc1-linux/bin')

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

assert sha(previous_path) == expected_digest
previous = json.loads(previous_path.read_text())
assert previous['status'] == 'STARTED'
assert previous['sources'] and not previous['unexpected_axioms']
E = D / ('bcauchy-' + attempt + '-' + str(time.time_ns()))
E.mkdir()
shutil.copy2(previous_path, E / 'previous_receipt.json')
shutil.copy2(previous_path.parent / 'input_config.json', E / 'input_config.json')
receipt = dict(previous)
receipt['attempt'] = attempt
receipt['evidence_dir'] = str(E)
receipt['continuation_of'] = {'receipt': str(previous_path), 'sha256': expected_digest,
                            'reason': 'Outer job ended after successful compile, axioms and target replay; normal Lake gate pending'}
receipt['previous_elapsed_seconds'] = previous.get('elapsed_seconds')
receipt['stages'] = []
for stage in previous['stages']:
    assert stage['exit_code'] == 0 and sha(stage['log']) == stage['log_sha256']
    dest = E / Path(stage['log']).name
    shutil.copy2(stage['log'], dest)
    receipt['stages'].append(dict(stage, log=str(dest), copied_from=stage['log']))
for module, source in receipt['sources'].items():
    assert previous['independent_kernel_replay'][module]
    assert not previous['normal_lake_target_passed'].get(module, False)
    for declaration in source['audit_declarations']:
        assert declaration in previous['axioms']
        assert set(previous['axioms'][declaration]) <= {'propext', 'Classical.choice', 'Quot.sound'}
    path = Path(*module.split('.')).with_suffix('.lean')
    snapshot = previous_path.parent / 'sources' / path
    assert sha(snapshot) == source['source_sha256'] == sha(R / path)
    assert sha(O / path.with_suffix('.olean')) == source['object_sha256']
    dest = E / 'sources' / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(snapshot, dest)
started = time.monotonic()
env = dict(os.environ, PATH=str(L) + ':' + os.environ['PATH'],
           LEAN_NUM_THREADS='2', LEAN_PATH=receipt['lean_path'])
config = json.loads((E / 'input_config.json').read_text())
assert sha(config['accepted_environment_receipt']) == config['accepted_environment_receipt_sha256']
accepted = json.loads(Path(config['accepted_environment_receipt']).read_text())

def check_accepted():
    for module, item in accepted['source_checks'].items():
        if item['accepted_status'].startswith('COMPILED'):
            assert sha(item['path']) == item['expected'], module
    for module, item in accepted['object_checks'].items():
        assert sha(O / Path(*module.split('.')).with_suffix('.olean')) == item['object_sha256'], module
    assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=R, text=True).strip() == accepted['git_head']

def save():
    receipt['continuation_elapsed_seconds'] = round(time.monotonic()-started, 3)
    receipt['elapsed_seconds'] = round(sum(stage['elapsed_seconds'] for stage in receipt['stages']), 3)
    (E / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')

try:
    check_accepted()
    for module, source in receipt['sources'].items():
        command = [str(L / 'lake'), 'env', 'lean', '-j2', '-M12000', str(Path(*module.split('.')).with_suffix('.lean'))]
        print(json.dumps({'stage': 'normal-lake-target-'+module, 'status': 'RUNNING', 'command': command}), flush=True)
        now = time.monotonic()
        try:
            p = subprocess.run(command, cwd=R, env=env, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=180)
            output, code = p.stdout, p.returncode
        except subprocess.TimeoutExpired as error:
            output, code = error.stdout or '', 124
            if isinstance(output, bytes): output = output.decode('utf-8', 'replace')
        log = E / ('normal-lake-target-' + module + '.log')
        log.write_text(output)
        stage = {'stage': 'normal-lake-target-'+module, 'command': command, 'exit_code': code,
                 'elapsed_seconds': round(time.monotonic()-now, 3), 'log': str(log), 'log_sha256': sha(log)}
        receipt['stages'].append(stage)
        print(output, flush=True)
        print(json.dumps(stage), flush=True)
        assert code == 0, 'normal Lake gate failed: ' + module
        assert sha(source['path']) == source['source_sha256']
        assert sha(O / Path(*module.split('.')).with_suffix('.olean')) == source['object_sha256']
        receipt['normal_lake_target_passed'][module] = True
        save()
    check_accepted()
    receipt['accepted_sources_unchanged_after'] = list(accepted['source_checks'])
    receipt['status'] = 'COMPILED_DEPENDENCY_AUDITED_REPLAYED'
    receipt['exit_code'] = 0
except BaseException as error:
    receipt['status'] = 'FAILED'
    receipt['exit_code'] = 1
    receipt['error'] = str(error)
    raise
finally:
    save()
    print(json.dumps({'status': receipt['status'], 'receipt': str(E/'receipt.json'), 'error': receipt.get('error')}), flush=True)
