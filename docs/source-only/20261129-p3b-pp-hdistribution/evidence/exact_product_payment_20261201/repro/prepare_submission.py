"""Freeze author-approved source bytes into a reproducible P2 target submission."""
import base64
import hashlib
import json
import re
import sys
from pathlib import Path

attempt, stem, expected = sys.argv[1:4]
assert re.fullmatch(r'[A-Za-z0-9_]+', attempt)
assert re.fullmatch(r'[A-Za-z0-9_]+', stem)
root = Path(__file__).resolve().parent
source = root / 'ImbalancedChen' / (stem + '.lean')
if not source.is_file():
    source = root / 'dependencies/ImbalancedChen' / (stem + '.lean')
data = source.read_bytes()
actual = hashlib.sha256(data).hexdigest()
assert actual == expected, (actual, expected)
text = data.decode()
public = re.findall(r'^(?:noncomputable\s+)?(?:def|abbrev|theorem|lemma)\s+([A-Za-z0-9_.]+)', text, re.M)
assert public and len(public) == len(set(public))
namespaces = re.findall(r'^namespace\s+([A-Za-z0-9_.]+)', text, re.M)
assert len(namespaces) == 1, 'Source declaration inventory requires review for nested namespaces'
namespace = namespaces[0]
environment_path = root / 'evidence/environment_final/receipt.json'
if not environment_path.is_file():
    environment_path = root / 'evidence/environment/receipt.json'
environment = json.loads(environment_path.read_text())
assert environment['status'] == 'ACCEPTED_ENVIRONMENT_REUSABLE'
config = {
    'attempt': attempt,
    'accepted_branch_head': environment['accepted_branch_head'],
    'accepted_environment_receipt': environment['evidence_dir'] + '/receipt.json',
    'accepted_environment_receipt_sha256': hashlib.sha256(environment_path.read_bytes()).hexdigest(),
    'targets': [{
        'module': 'ImbalancedChen.' + stem,
        'path': 'ImbalancedChen/' + stem + '.lean',
        'source_text': text,
        'source_sha256': expected,
        'audit_declarations': [namespace + '.' + name for name in public],
        'compile_timeout_seconds': 180,
    }],
}
dependencies = {}
for old_path in sorted((root / 'evidence').glob('*/receipt.json'), key=lambda p: p.stat().st_mtime):
    old = json.loads(old_path.read_text())
    if old.get('status') != 'COMPILED_DEPENDENCY_AUDITED_REPLAYED':
        continue
    for module, item in old['sources'].items():
        if module == 'ImbalancedChen.' + stem:
            continue
        dependencies[module] = {
            'module': module, 'source_sha256': item['source_sha256'],
            'object_sha256': item['object_sha256'],
            'accepted_receipt': old['evidence_dir'] + '/receipt.json',
            'accepted_receipt_sha256': hashlib.sha256(old_path.read_bytes()).hexdigest(),
        }
config['compiled_dependencies'] = list(dependencies.values())
directory = root / 'evidence' / attempt
directory.mkdir(parents=True, exist_ok=True)
assert not (directory / 'receipt.json').exists(), 'Do not overwrite prior attempt evidence'
(directory / 'input_config.json').write_text(json.dumps(config, indent=2, ensure_ascii=False) + '\n')
driver_b64 = base64.b64encode((root / 'verify_payment.py').read_bytes()).decode()
config_b64 = base64.b64encode(json.dumps(config, ensure_ascii=False).encode()).decode()
outer = '''import base64,io,json,subprocess,sys,tarfile,time
from pathlib import Path
D=Path('/workspace/p3b-actual-sw-verify-20261201-94790d4')
driver=D/'verify_bpayment.py';driver.write_bytes(base64.b64decode(DRIVER_B64))
cfg=D/('bpayment-input-'+ATTEMPT+'-'+str(time.time_ns())+'.json');cfg.write_bytes(base64.b64decode(CONFIG_B64))
p=subprocess.Popen([sys.executable,str(driver),str(cfg)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,bufsize=1)
lines=[]
for line in p.stdout:
 print(line,end='',flush=True)
 lines.append(line)
p.wait()
receipt=None
for line in ''.join(lines).splitlines():
 try:
  v=json.loads(line)
  if 'receipt' in v:receipt=Path(v['receipt'])
 except (ValueError,TypeError):pass
assert receipt is not None,'No receipt path returned'
bundle=io.BytesIO()
with tarfile.open(fileobj=bundle,mode='w:gz') as tar:
 for path in sorted(receipt.parent.rglob('*')):
  if path.is_file():tar.add(path,arcname=str(Path(ATTEMPT)/path.relative_to(receipt.parent)),recursive=False)
print(json.dumps({'bundle_b64':base64.b64encode(bundle.getvalue()).decode(),'evidence_dir':str(receipt.parent),'attempt':ATTEMPT}),flush=True)
sys.exit(p.returncode)
'''.replace('DRIVER_B64', repr(driver_b64)).replace('CONFIG_B64', repr(config_b64)).replace('ATTEMPT', repr(attempt))
command = "python3 - <<'BPAYMENT_SUBMISSION'\n" + outer + "\nBPAYMENT_SUBMISSION"
(directory / 'submission_command.txt').write_text(command + '\n')
print(json.dumps({'command': command, 'attempt': attempt, 'declarations': public, 'source_sha256': actual}))
