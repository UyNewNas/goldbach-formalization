"""Independently replay exactly the 26 selected historical cache modules."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

w = Path(sys.argv[1]).resolve()
bindings = json.loads((w / 'historical-cache-records.json').read_text())
assert len(bindings) == 26
by_module = {r['module']: r for r in bindings}
assert len(by_module) == 26
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
env = dict(os.environ, LEAN_PATH=(w / 'lean-path.txt').read_text().strip())

def replay(module):
    binding = by_module[module]
    source = w / binding['copied_source']
    obj = w / 'lib' / (module.replace('.', '/') + '.olean')
    assert not obj.is_symlink() and obj.is_file()
    assert sha(source) == binding['source_sha256']
    assert sha(obj) == binding['object_sha256']
    raw = source.read_bytes()
    assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == binding['source_git_blob']
    log = w / 'logs' / ('cache-kernel-' + module + '.log')
    command = ['/usr/bin/time', '-f', 'elapsed=%e rss_kb=%M exit=%x',
               '/opt/lean/bin/leanchecker', module]
    begin = time.monotonic()
    try:
        with log.open('w') as out:
            run = subprocess.run(command, cwd=w / 'src', env=env,
                                 stdout=out, stderr=subprocess.STDOUT, timeout=180)
        code = run.returncode
    except subprocess.TimeoutExpired:
        code = 124
    assert sha(obj) == binding['object_sha256']
    record = {
        'module': module, 'source_sha256': binding['source_sha256'],
        'source_git_blob': binding['source_git_blob'],
        'object_sha256': binding['object_sha256'],
        'verification_kind': 'direct_leanchecker_replay',
        'command': command, 'exit_code': code,
        'elapsed_seconds': time.monotonic() - begin, 'log': str(log),
    }
    print(json.dumps(record), flush=True)
    if code:
        print(log.read_text()[-12000:], flush=True)
    return record

records = []
sentinels = ['ImbalancedChen.Part3OriginalWeightedPetersson',
             'ImbalancedChen.Part3OriginalPeterssonNormalizedOrbits']
for batch in [sentinels, [m for m in by_module if m not in sentinels]]:
    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = {pool.submit(replay, module): module for module in batch}
        for future in as_completed(futures):
            record = future.result()
            records.append(record)
            (w / 'cache-kernel-records.json').write_text(
                json.dumps(sorted(records, key=lambda r: r['module']), indent=2) + '\n')
            if record['exit_code']:
                for pending in futures:
                    pending.cancel()
                raise RuntimeError('Selected historical cache kernel replay failed')
assert len(records) == 26 and all(r['exit_code'] == 0 for r in records)
print(json.dumps({'selected_historical_cache_kernel_pass': 26,
                  'historical_sources_recompiled': 0}), flush=True)
