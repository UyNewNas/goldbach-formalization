from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import time

stage = Path(__file__).resolve().parent
env = os.environ.copy()
env['LEAN_PATH'] = (stage / 'ordered_lean_path.txt').read_text().strip()
lean = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean'
checker = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/leanchecker'
names = ['P3BM001ActualSquareE2W4SmoothCoprime', 'P3BM001ActualSquareE2W4PacketMass']
receipts = []

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def run(label, command, source, obj):
    log = stage / 'logs' / (label + '.log')
    start = time.monotonic()
    with log.open('wb') as out:
        try:
            code = subprocess.run(command, cwd=stage, env=env, stdout=out,
                                  stderr=subprocess.STDOUT, timeout=180).returncode
        except subprocess.TimeoutExpired:
            code = 124
    text = log.read_text(errors='replace')
    receipt = {'label': label, 'command': command, 'cwd': str(stage),
               'exit_code': code, 'elapsed_seconds': time.monotonic()-start,
               'source': str(source), 'source_sha256': sha(source),
               'object': str(obj), 'object_sha256': sha(obj) if obj.exists() else None,
               'log': str(log), 'log_bytes': log.stat().st_size, 'log_sha256': sha(log),
               'fresh_replay_all_imports': False}
    receipts.append(receipt)
    log.with_suffix('.receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    (stage / 'final_verification_receipts.json').write_text(json.dumps(receipts, indent=2)+'\n')
    print(json.dumps(receipt), flush=True)
    if code or re.search(r'declaration uses [\x27`]sorry[\x27`]', text):
        print(text, flush=True)
        raise SystemExit(code or 1)
    return text

# The arithmetic source is unchanged and its successful source/object receipt
# is reused. Rebuild only the final changed packet source and the audit consumer.
for name in [names[1], 'AuditPacketMass']:
    src = stage / ('ImbalancedChen' if name != 'AuditPacketMass' else '') / (name+'.lean')
    obj = stage / 'lib' / ('ImbalancedChen' if name != 'AuditPacketMass' else '') / (name+'.olean')
    for suffix in ['', '.private', '.server']:
        p = Path(str(obj)+suffix)
        if p.is_symlink():
            p.unlink()
    text = run('final_compile_'+name, [lean, '-o', str(obj), str(src)], src, obj)
    if name == 'AuditPacketMass':
        entries = re.findall(r'depends on axioms:\s*\[([^]]*)\]', text, re.S)
        assert len(entries) == 6, len(entries)
        for entry in entries:
            assert set(x.strip() for x in entry.split(',')) <= {'propext','Classical.choice','Quot.sound'}, entry
        assert 'PACKET_DECLARATION_GRAPH_WRITTEN' in text
        print(text, flush=True)

for name in names:
    module = 'ImbalancedChen.'+name
    src = stage / 'ImbalancedChen' / (name+'.lean')
    obj = stage / 'lib/ImbalancedChen' / (name+'.olean')
    assert obj.is_file() and not obj.is_symlink()
    text = run('kernel_'+name, [checker, '--verbose', module], src, obj)
    assert 'replaying '+module in text, text
    print(text, flush=True)

print('B6_ACTUAL_PACKET_FINAL_VERIFIED', flush=True)
