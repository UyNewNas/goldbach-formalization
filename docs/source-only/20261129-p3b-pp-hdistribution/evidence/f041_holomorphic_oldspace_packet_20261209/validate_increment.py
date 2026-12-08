"""Verify exact successful compilations, independent kernels, and consumer closure."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

w = Path(sys.argv[1]).resolve()
modules = ['ImbalancedChen.Part3NativeHolomorphicFourierNormalization', 'ImbalancedChen.Part3OriginalHolomorphicCuspFrames', 'ImbalancedChen.Part3OriginalHolomorphicFiniteDimension', 'ImbalancedChen.Part3Gamma0QuotientContinuousFaithfulness', 'ImbalancedChen.Part3OriginalHolomorphicPeterssonSpace', 'ImbalancedChen.Part3OriginalPeterssonFourierFactors', 'ImbalancedChen.Part3OriginalPeterssonPretrace', 'ImbalancedChen.Part3ActualHolomorphicOldspacePacket', 'HolomorphicOldspaceApplicationCheck']

sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
records = []
for module in modules:
    rel = module.replace('.', '/')
    source = w / 'src' / (rel + '.lean')
    obj = w / 'lib' / (rel + '.olean')
    found = []
    for path in sorted(w.glob('*-records.json')):
        if path.name in ['compile-records.json', 'kernel-records.json']:
            continue
        for r in json.loads(path.read_text()):
            if (r.get('module') == module and r.get('exit_code') == 0
                    and r.get('source_sha256') == sha(source)
                    and r.get('object_sha256') == sha(obj)):
                found.append(r)
    assert found, f'No strict source/object match for {module}'
    record = found[-1]
    assert '-DElab.async=false' in record['command']
    assert '-DwarningAsError=true' in record['command']
    assert obj.is_file() and not obj.is_symlink()
    records.append(record)
(w / 'compile-records.json').write_text(json.dumps(records, indent=2) + '\n')
env = dict(os.environ, LEAN_PATH=(w / 'lean-path.txt').read_text().strip())
kernels = []
for module in modules:
    log = w / 'logs' / ('kernel-' + module + '.log')
    command = ['/usr/bin/time', '-f', 'elapsed=%e rss_kb=%M exit=%x',
               '/opt/lean/bin/leanchecker', module]
    begin = time.monotonic()
    with log.open('w') as out:
        run = subprocess.run(command, cwd=w / 'src', env=env,
                             stdout=out, stderr=subprocess.STDOUT, timeout=240)
    record = {'module': module, 'command': command, 'exit_code': run.returncode,
              'elapsed_seconds': time.monotonic() - begin, 'log': str(log)}
    kernels.append(record)
    (w / 'kernel-records.json').write_text(json.dumps(kernels, indent=2) + '\n')
    print(json.dumps(record), flush=True)
    print(log.read_text()[-3000:], flush=True)
    assert run.returncode == 0
log = w / 'logs' / 'audit-holomorphic-oldspace.log'
command = ['/usr/bin/time', '-f', 'elapsed=%e rss_kb=%M exit=%x',
           '/opt/lean/bin/lean', '-DElab.async=false', '-DwarningAsError=true',
           'AuditHolomorphicOldspace.lean']
begin = time.monotonic()
with log.open('w') as out:
    run = subprocess.run(command, cwd=w / 'src', env=env,
                         stdout=out, stderr=subprocess.STDOUT, timeout=330)
record = {'command': command, 'exit_code': run.returncode,
          'elapsed_seconds': time.monotonic() - begin, 'log': str(log)}
(w / 'audit-record.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record), flush=True)
if run.returncode:
    print(log.read_text()[-18000:], flush=True)
else:
    closure = json.loads((w / 'src/holomorphic-oldspace-closure.json').read_text())
    print(json.dumps({k: v for k, v in closure.items() if k != 'project_modules'}), flush=True)
    print('project_module_count=' + str(len(closure['project_modules'])), flush=True)
assert run.returncode == 0
