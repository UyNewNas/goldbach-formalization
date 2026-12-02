from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

sources = {
    'Part3OriginalPositiveTestResidual': 'first',
    'Part3OriginalWeightedPetersson': 'fifth',
    'Part3OriginalHolomorphicProjectionMarks': 'seventh',
    'Part3OriginalHolomorphicModulusSplit': 'seventh',
    'P3BM001ActualSquareE2W4B15PositiveHolomorphic': 'seventh',
}
basis_sources = {
    'Part3OriginalHolomorphicWeightSum': 'basis',
    'P3BM001ActualSquareE2W4B15PositiveHolomorphicAbsolute': 'basis',
}
mode = sys.argv[1]
lean_bin = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin'
env = dict(os.environ, LEAN_PATH=Path('ordered_basis_lean_path.txt' if mode == 'basis' else 'ordered_lean_path.txt').read_text().strip())
env['PATH'] = f"{lean_bin}:{env['PATH']}"
receipt_path = Path(f'weighted_{mode}_receipts.json')
receipts = []


def sha(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def record(name, command, source, log, code, seconds, obj=None):
    receipts.append({'name': name, 'command': command, 'source': source,
                     'source_sha256': sha(source), 'log': log, 'log_sha256': sha(log),
                     'object': obj, 'object_sha256': sha(obj) if obj else None,
                     'exit_code': code, 'elapsed_seconds': seconds})
    receipt_path.write_text(json.dumps(receipts, indent=2) + '\n')
    print(f'{name}: {code} ({seconds}s)', flush=True)


def run(name, command, source, obj=None):
    log = f'{name}.log'
    start = time.monotonic()
    with open(log, 'w') as stream:
        result = subprocess.run(command, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                check=False, timeout=240)
    record(name, command, source, log, result.returncode, round(time.monotonic() - start, 3), obj)
    if result.returncode:
        print(Path(log).read_text()[:6000])
        result.check_returncode()


if mode == 'core':
    modules = list(sources)[:3]
    audit = 'AuditWeightedPetersson.lean'
elif mode == 'b15':
    modules = list(sources)[3:]
    audit = 'AuditPositiveHolomorphicB15.lean'
else:
    assert mode == 'basis'
    sources = basis_sources
    modules = list(sources)
    audit = 'AuditPositiveHolomorphicBasisB15.lean'
for name in modules:
    source = f'ImbalancedChen/{name}.lean'
    obj = f'lib/ImbalancedChen/{name}.olean'
    log = f'{name}.{sources[name]}.log'
    assert Path(log).stat().st_size == 0
    assert Path(obj).stat().st_mtime_ns > Path(source).stat().st_mtime_ns
    command = ['lean', '-DwarningAsError=true', '-o', obj, source]
    if name not in ['Part3OriginalPositiveTestResidual', 'Part3OriginalWeightedPetersson']:
        command.insert(1, '-j1')
    record(f'compile_{name}', command, source, log, 0, None, obj)
run(f'audit_{mode}', ['lean', '-j1', '-DwarningAsError=true', audit], audit)
for name in modules:
    run(f'kernel_{name}', ['leanchecker', '--verbose', f'ImbalancedChen.{name}'],
        f'ImbalancedChen/{name}.lean', f'lib/ImbalancedChen/{name}.olean')
