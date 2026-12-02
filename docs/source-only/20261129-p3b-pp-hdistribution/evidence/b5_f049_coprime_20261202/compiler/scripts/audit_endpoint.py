from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

stage = Path(__file__).resolve().parents[1]
env = os.environ.copy()
env['LEAN_PATH'] = (stage / 'ordered_lean_path.txt').read_text().strip()
lean = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean'
checker = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/leanchecker'
tasks = [
    ('AuditF049Endpoint', [lean, '-o', str(stage/'lib/AuditF049Endpoint.olean'),
                          str(stage/'AuditF049Endpoint.lean')],
     stage/'AuditF049Endpoint.lean', stage/'lib/AuditF049Endpoint.olean'),
    ('kernel_ImbalancedChen.RealHalfProductMassEndpoint',
     [checker, '--verbose', 'ImbalancedChen.RealHalfProductMassEndpoint'],
     stage/'ImbalancedChen/RealHalfProductMassEndpoint.lean',
     stage/'lib/ImbalancedChen/RealHalfProductMassEndpoint.olean')]
receipts = []
for label, cmd, source, obj in tasks:
    log = stage/'logs'/(label+'.log')
    start = time.monotonic()
    print('START '+label, flush=True)
    with log.open('wb') as out:
        try:
            result = subprocess.run(cmd, cwd=stage, env=env, stdout=out,
                                    stderr=subprocess.STDOUT, timeout=180)
            code = result.returncode
        except subprocess.TimeoutExpired:
            code = 124
    receipt = {'label':label, 'command':cmd, 'cwd':str(stage), 'exit_code':code,
               'elapsed_seconds':time.monotonic()-start,
               'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
               'object_sha256':hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None,
               'log':str(log),'log_bytes':log.stat().st_size,
               'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest(),
               'fresh_replay_all_imports':False}
    receipts.append(receipt)
    log.with_suffix('.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    text = log.read_text(errors='replace')
    print(text, flush=True)
    if code:
        raise SystemExit(code)
    if label.startswith('kernel_'):
        assert 'replaying ImbalancedChen.RealHalfProductMassEndpoint' in text
    else:
        matches = re.findall(r'depends on axioms:\s*\[([^]]*)\]', text, re.S)
        assert len(matches) == 8, len(matches)
        for entry in matches:
            assert set(x.strip() for x in entry.split(',')) <= {'propext','Classical.choice','Quot.sound'},entry
        assert 'F049_DECLARATION_GRAPH_WRITTEN' in text
    print('PASS '+label, flush=True)
(stage/'endpoint_audit_receipts.json').write_text(json.dumps(receipts,indent=2)+'\n')
print('F049_STRICT_ENDPOINT_AUDIT_PASS',flush=True)
