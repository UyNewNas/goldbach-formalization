"""Prepare a reproducible P2 command for the read-only environment check."""
import base64
import json
import zlib
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
attempt = sys.argv[1] if len(sys.argv) > 1 else 'environment'
driver = base64.b64encode((root / 'verify_environment.py').read_bytes()).decode()
config = base64.b64encode(zlib.compress((root / 'environment_config.json').read_bytes())).decode()
outer = '''import base64,io,json,subprocess,sys,tarfile,time,zlib
from pathlib import Path
D=Path('/workspace/p3b-actual-sw-verify-20261201-94790d4')
p=D/'verify_bpayment_environment.py';p.write_bytes(base64.b64decode(DRIVER))
c=D/('bpayment-environment-input-'+str(time.time_ns())+'.json');c.write_bytes(zlib.decompress(base64.b64decode(CONFIG)))
r=subprocess.run([sys.executable,str(p),str(c)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(r.stdout,flush=True)
receipt=None
for line in r.stdout.splitlines():
 try:
  obj=json.loads(line)
  if 'receipt' in obj:receipt=Path(obj['receipt'])
 except (ValueError,TypeError):pass
assert receipt is not None
out=io.BytesIO()
with tarfile.open(fileobj=out,mode='w:gz') as t:
 for x in sorted(receipt.parent.rglob('*')):
  if x.is_file():t.add(x,arcname=str(Path(ATTEMPT)/x.relative_to(receipt.parent)),recursive=False)
print(json.dumps({'bundle_b64':base64.b64encode(out.getvalue()).decode(),'evidence_dir':str(receipt.parent),'attempt':ATTEMPT}),flush=True)
sys.exit(r.returncode)
'''.replace('DRIVER', repr(driver)).replace('CONFIG', repr(config)).replace('ATTEMPT', repr(attempt))
command = "python3 - <<'BPAYMENT_ENVIRONMENT'\n" + outer + "\nBPAYMENT_ENVIRONMENT"
directory = root / 'evidence' / attempt
directory.mkdir(parents=True, exist_ok=True)
(directory / 'submission_command.txt').write_text(command + '\n')
print(json.dumps({'command': command}))
