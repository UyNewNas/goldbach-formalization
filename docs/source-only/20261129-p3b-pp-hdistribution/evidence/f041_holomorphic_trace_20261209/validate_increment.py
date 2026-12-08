"""Strict source/object bindings, six kernel checks, and the actual consumer closure."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

w = Path(sys.argv[1]).resolve()
modules = [
    'ImbalancedChen.Part3OriginalPeterssonHighStrip',
    'ImbalancedChen.Part3OriginalHighStripFourierMass',
    'ImbalancedChen.Part3OriginalHolomorphicBasisMass',
    'ImbalancedChen.Part3OriginalHolomorphicWeightSum',
    'ImbalancedChen.Part3ActualHolomorphicTrace',
    'HolomorphicTraceApplicationCheck',
]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
records = []
for module in modules:
    rel = module.replace('.', '/')
    source = w / 'src' / (rel + '.lean')
    obj = w / 'lib' / (rel + '.olean')
    found = []
    for path in sorted(w.glob('*-records.json')):
        if path.name in ['compile-records.json', 'kernel-records.json',
                         'cache-kernel-records.json', 'historical-cache-records.json']:
            continue
        data = json.loads(path.read_text())
        if not isinstance(data, list):
            continue
        for record in data:
            if (record.get('module') == module and record.get('exit_code') == 0
                    and record.get('source_sha256') == sha(source)
                    and record.get('object_sha256') == sha(obj)):
                found.append(record)
    assert found, 'No strict source/object match for ' + module
    record = found[-1]
    assert '-DElab.async=false' in record['command']
    assert '-DwarningAsError=true' in record['command']
    assert obj.is_file() and not obj.is_symlink()
    records.append(record)
(w / 'compile-records.json').write_text(json.dumps(records, indent=2) + '\n')
cache = json.loads((w / 'cache-kernel-records.json').read_text())
assert len(cache) == 26 and all(r['exit_code'] == 0 for r in cache)
env = dict(os.environ, LEAN_PATH=(w / 'lean-path.txt').read_text().strip())

def kernel(module):
    log = w / 'logs' / ('kernel-' + module + '.log')
    command = ['/usr/bin/time', '-f', 'elapsed=%e rss_kb=%M exit=%x',
               '/opt/lean/bin/leanchecker', module]
    begin = time.monotonic()
    with log.open('w') as out:
        run = subprocess.run(command, cwd=w / 'src', env=env,
                             stdout=out, stderr=subprocess.STDOUT, timeout=240)
    record = {'module': module, 'command': command, 'exit_code': run.returncode,
              'elapsed_seconds': time.monotonic() - begin, 'log': str(log)}
    print(json.dumps(record), flush=True)
    print(log.read_text()[-2000:], flush=True)
    return record

kernels = []
with ThreadPoolExecutor(max_workers=2) as pool:
    futures = [pool.submit(kernel, m) for m in modules]
    for future in as_completed(futures):
        record = future.result()
        kernels.append(record)
        (w / 'kernel-records.json').write_text(
            json.dumps(sorted(kernels, key=lambda r: r['module']), indent=2) + '\n')
        assert record['exit_code'] == 0
log = w / 'logs/audit-holomorphic-trace.log'
command = ['/usr/bin/time', '-f', 'elapsed=%e rss_kb=%M exit=%x',
           '/opt/lean/bin/lean', '-DElab.async=false', '-DwarningAsError=true',
           'AuditHolomorphicTrace.lean']
begin = time.monotonic()
with log.open('w') as out:
    run = subprocess.run(command, cwd=w / 'src', env=env,
                         stdout=out, stderr=subprocess.STDOUT, timeout=360)
record = {'command': command, 'exit_code': run.returncode,
          'elapsed_seconds': time.monotonic() - begin, 'log': str(log)}
(w / 'audit-record.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record), flush=True)
if run.returncode:
    print(log.read_text()[-20000:], flush=True)
else:
    closure = json.loads((w / 'src/holomorphic-trace-closure.json').read_text())
    print(json.dumps({k: v for k, v in closure.items() if k != 'project_modules'}), flush=True)
    print('project_module_count=' + str(len(closure['project_modules'])), flush=True)
assert run.returncode == 0
subprocess.run([sys.executable, str(w / 'build_consumption.py'), str(w)], check=True)
