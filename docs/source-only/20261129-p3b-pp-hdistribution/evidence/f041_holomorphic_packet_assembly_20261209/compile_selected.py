import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

base = Path(sys.argv[1]).resolve()
tag = sys.argv[2]
modules = sys.argv[3:]
env = os.environ.copy()
env['LEAN_PATH'] = (base / 'lean-path.txt').read_text().strip()
records = []
for module in modules:
    rel = module.replace('.', '/')
    source = base / 'src' / (rel + '.lean')
    obj = base / 'lib' / (rel + '.olean')
    ilean = obj.with_suffix('.ilean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    for path in (obj, ilean):
        if path.is_symlink():
            path.unlink()
    command = ['/opt/lean/bin/lean', '-DElab.async=false', '-DwarningAsError=true',
               '-o', str(obj), '-i', str(ilean), rel + '.lean']
    started = time.monotonic()
    try:
        result = subprocess.run(command, cwd=base / 'src', env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                timeout=180)
        code, output = result.returncode, result.stdout
    except subprocess.TimeoutExpired as exc:
        code, output = 124, exc.stdout or b''
    log = base / 'logs' / (tag + '-' + module + '.log')
    log.write_bytes(output)
    record = {'module': module, 'command': command, 'cwd': str(base / 'src'),
              'exit_code': code, 'elapsed_seconds': time.monotonic() - started,
              'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
              'log': str(log)}
    if code == 0:
        record['object_sha256'] = hashlib.sha256(obj.read_bytes()).hexdigest()
    records.append(record)
    print(json.dumps(record), flush=True)
    print(output.decode(errors='replace')[-24000:], flush=True)
(base / (tag + '-records.json')).write_text(json.dumps(records, indent=2) + '\n')
