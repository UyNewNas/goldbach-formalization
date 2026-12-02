from pathlib import Path
import hashlib
import json
import os
import subprocess
import time
import sys

stage = Path(__file__).resolve().parents[1]
lean = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean'
env = os.environ.copy()
env['LEAN_PATH'] = (stage / 'ordered_lean_path.txt').read_text().strip()
names = sys.argv[1:] or ['RealHalfProductMassEndpoint', 'P3BActualCoprimeMeanCorrection']
receipts = []
failed = False
for name in names:
    source = stage / 'ImbalancedChen' / (name + '.lean')
    obj = stage / 'lib/ImbalancedChen' / (name + '.olean')
    assert not obj.is_symlink()
    log = stage / 'logs' / ('candidate_' + name + '.log')
    start = time.monotonic()
    cmd = [lean, '-o', str(obj), str(source)]
    print('START ' + name, flush=True)
    with log.open('wb') as f:
        try:
            p = subprocess.run(cmd, cwd=stage, env=env, stdout=f,
                               stderr=subprocess.STDOUT, timeout=180)
            code = p.returncode
        except subprocess.TimeoutExpired:
            code = 124
    receipt = {'module': 'ImbalancedChen.' + name, 'command': cmd,
               'cwd': str(stage), 'exit_code': code,
               'elapsed_seconds': time.monotonic() - start,
               'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
               'object_sha256': hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None,
               'log': str(log), 'log_bytes': log.stat().st_size,
               'log_sha256': hashlib.sha256(log.read_bytes()).hexdigest()}
    receipts.append(receipt)
    log.with_suffix('.receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(('PASS ' if code == 0 else 'FAIL ') + name, flush=True)
    print(log.read_text(errors='replace')[-22000:], flush=True)
    failed = failed or code != 0
(stage / 'candidate_compilation_receipts.json').write_text(json.dumps(receipts, indent=2) + '\n')
raise SystemExit(1 if failed else 0)
