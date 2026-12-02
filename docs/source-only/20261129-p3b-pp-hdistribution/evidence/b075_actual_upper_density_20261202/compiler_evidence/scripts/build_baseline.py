from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument('--limit-seconds', type=int, default=1740)
parser.add_argument('--module-timeout', type=int, default=180)
parser.add_argument('--until', default='')
args = parser.parse_args()
stage = Path(__file__).resolve().parent
manifest = json.loads((stage / 'stage_manifest.json').read_text())
if manifest['unresolved_external_imports']:
    raise SystemExit('UNRESOLVED_EXTERNAL ' + repr(manifest['unresolved_external_imports']))
lean = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean'
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(stage / 'baseline/lib'), str(stage / 'reuse/lib')] + manifest['external_lean_paths'])
started = time.monotonic()
order = manifest['baseline_compile_order']
completed = []
for index, module in enumerate(order):
    rel = module.replace('.', '/')
    src = stage / 'baseline' / (rel + '.lean')
    out = stage / 'baseline/lib' / (rel + '.olean')
    stamp = stage / 'baseline/logs' / (module + '.pass.json')
    log = stage / 'baseline/logs' / (module + '.log')
    expected = manifest['source_map'][module]['sha256']
    if hashlib.sha256(src.read_bytes()).hexdigest() != expected:
        raise SystemExit('SOURCE_CHANGED ' + module)
    if stamp.is_file() and out.is_file():
        prior = json.loads(stamp.read_text())
        if prior['source_sha256'] == expected and prior['object_sha256'] == hashlib.sha256(out.read_bytes()).hexdigest():
            print('RESUME_PASS ' + module, flush=True)
            completed.append(module)
            if args.until and module == args.until:
                break
            continue
    remaining = args.limit_seconds - (time.monotonic() - started)
    if remaining < 15:
        print('CHECKPOINT_LIMIT ' + module, flush=True)
        break
    out.parent.mkdir(parents=True, exist_ok=True)
    print('START ' + str(index + 1) + '/' + str(len(order)) + ' ' + module, flush=True)
    begin = time.monotonic()
    command = [lean, '-o', str(out.relative_to(stage / 'baseline')), str(src.relative_to(stage / 'baseline'))]
    with log.open('wb') as stream:
        try:
            result = subprocess.run(command, cwd=stage / 'baseline', env=env, stdout=stream,
                                    stderr=subprocess.STDOUT,
                                    timeout=min(args.module_timeout, max(1, int(remaining))))
            exit_code = result.returncode
        except subprocess.TimeoutExpired:
            exit_code = 124
    seconds = time.monotonic() - begin
    if exit_code != 0:
        print('FAIL ' + module + ' exit=' + str(exit_code), flush=True)
        print(log.read_text(errors='replace')[-12000:], flush=True)
        raise SystemExit(exit_code)
    receipt = {'module': module, 'source_sha256': expected,
               'object_sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
               'command': command, 'exit_code': 0, 'elapsed_seconds': seconds,
               'log': str(log), 'phase': 'unchanged_baseline'}
    stamp.write_text(json.dumps(receipt, indent=2) + '\n')
    completed.append(module)
    print('PASS ' + module + ' seconds=' + str(round(seconds, 3)), flush=True)
    if args.until and module == args.until:
        break
print(json.dumps({'completed_this_invocation_including_resume': len(completed),
                  'total_baseline_to_compile': len(order),
                  'seconds': time.monotonic() - started}), flush=True)
