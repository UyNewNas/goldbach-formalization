from pathlib import Path
import os, subprocess, json, hashlib, time, re
from datetime import datetime, timezone

ROOT = Path('/workspace/mainline-c-collision-20261202')
OUT = ROOT / 'final-verification'
LIB = ROOT / 'lib'
LEAN = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean'
CHECKER = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/leanchecker'
MATHLIB = '/workspace/blue-member-build/.lake/packages/mathlib'
EXPECTED_MATHLIB = 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'
EXPECTED_LEAN = 'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'
EXPECTED_CHECKER = 'ed46f21c763051c26f89481096cbaaf5db9665d674d602e3daf3391613ba0e6a'
EXPECTED_F073 = 'a51438ad2863a43175832c53e9f733cbfa48462d130d369ac07556f57670c179'
FLAGS = ['-j1', '-M12000', '-DwarningAsError=true', '-DautoImplicit=false', '--root=' + str(ROOT)]

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

OUT.mkdir(exist_ok=True)
receipt_path = OUT / 'receipt.json'
receipt_path.unlink(missing_ok=True)
manifest_path = OUT / 'source-manifest.json'
manifest = json.loads(manifest_path.read_text())
targets = manifest['targets']
expected_declarations = manifest['declarations']
audit_path = OUT / 'AuditWRoundedCollision.lean'
audit_hash = sha(audit_path)
runner_hash = sha(__file__)
manifest_hash = sha(manifest_path)
env = os.environ.copy()
env['LEAN_PATH'] = (ROOT / 'lean-path.txt').read_text().strip()
if env['LEAN_PATH'].split(':')[0] != str(LIB):
    raise RuntimeError('Current target root must be first in LEAN_PATH')
if sha(LEAN) != EXPECTED_LEAN or sha(CHECKER) != EXPECTED_CHECKER:
    raise RuntimeError('Lean binary pin changed')
mathlib_revision = subprocess.check_output(['git', '-C', MATHLIB, 'rev-parse', 'HEAD'], text=True).strip()
if mathlib_revision != EXPECTED_MATHLIB:
    raise RuntimeError('Mathlib pin changed')
source_paths = {r['module']: ROOT / (r['module'].replace('.', '/') + '.lean') for r in targets}
for row in targets:
    source = source_paths[row['module']]
    if sha(source) != row['source_sha256']:
        raise RuntimeError('Source pin mismatch: ' + row['module'])
    if re.search(r'\b(?:axiom|sorry|admit|native_decide|unsafe|sorryAx)\b', source.read_text()):
        raise RuntimeError('Forbidden source token: ' + row['module'])
audit_declarations = re.findall(r'^#print axioms (\S+)$', audit_path.read_text(), re.M)
if audit_declarations != expected_declarations or len(set(audit_declarations)) != len(audit_declarations):
    raise RuntimeError('Audit manifest mismatch or duplicate declarations')
provider = manifest['unchanged_recompiled_provider']
provider_source = ROOT / (provider['module'].replace('.', '/') + '.lean')
if sha(provider_source) != provider['source_sha256']:
    raise RuntimeError('Unchanged recompiled provider source pin mismatch')

def imported_providers():
    imports = set()
    for source in list(source_paths.values()) + [audit_path]:
        imports.update(re.findall(r'^import (\S+)$', source.read_text(), re.M))
    result = {}
    for module in sorted(imports - set(source_paths)):
        rel = Path(module.replace('.', '/') + '.olean')
        path = next((Path(base) / rel for base in env['LEAN_PATH'].split(':') if (Path(base) / rel).is_file()), None)
        if path is None:
            raise RuntimeError('Missing imported provider: ' + module)
        result[module] = {'olean_sha256': sha(path), 'resolved_path': str(path.resolve())}
    return result

providers_before = imported_providers()
accepted_providers = {
    'ImbalancedChen.P2OriginalLowerWRoundedSignedTensor': '76810eba9bc4c80310f1495cb2ecb167d2fe3fa359341e1e12fa7b9d5a28a37f',
    'ImbalancedChen.P5OriginalSourceBankFullVonMangoldtCount': 'd569820f261b9c2f26fcf642c6813d1577327dcea396666f1962bef70f3e2ec3'
}
for module, expected_hash in accepted_providers.items():
    if providers_before[module]['olean_sha256'] != expected_hash:
        raise RuntimeError('Previously accepted provider differs: ' + module)
numeric = LIB / 'ImbalancedChen/F073Auto/Final.olean'
if sha(numeric) != EXPECTED_F073:
    raise RuntimeError('Accepted F073 certificate object differs')

# Remove only these targets, including any symlink itself, before the fresh build.
for row in targets:
    name = row['module'].split('.')[-1]
    for path in (LIB / 'ImbalancedChen').glob(name + '.olean*'):
        path.unlink()

def run(command, log):
    started = time.monotonic()
    result = subprocess.run(command, cwd=ROOT, env=env, text=True, capture_output=True, timeout=180)
    log.write_text(result.stdout + result.stderr)
    record = {'command': command, 'exit_code': result.returncode,
              'seconds': round(time.monotonic() - started, 3), 'log_sha256': sha(log)}
    print(json.dumps(record), flush=True)
    if result.stdout or result.stderr:
        print(result.stdout + result.stderr, flush=True)
    if result.returncode:
        raise RuntimeError('Verification failed: ' + str(log))
    return record

started_at = datetime.now(timezone.utc).isoformat()
results = []
for row in targets:
    module = row['module']
    name = module.split('.')[-1]
    obj = LIB / (module.replace('.', '/') + '.olean')
    record = dict(row)
    record['compile'] = run([LEAN, *FLAGS, '-o', str(obj), str(source_paths[module])], OUT / (name + '.compile.log'))
    if not obj.is_file() or obj.is_symlink() or obj.resolve().parent != (LIB / 'ImbalancedChen').resolve():
        raise RuntimeError('Target did not produce a fresh owned object: ' + module)
    results.append(record)
for record in results:
    module = record['module']
    name = module.split('.')[-1]
    record['independent_replay'] = run([CHECKER, module], OUT / (name + '.replay.log'))
    record['objects'] = {p.name: sha(p) for p in sorted((LIB / 'ImbalancedChen').glob(name + '.olean*'))}

audit_record = run([LEAN, *FLAGS, str(audit_path)], OUT / 'axioms.log')
audit_text = (OUT / 'axioms.log').read_text()
matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit_text, re.S)
found = {name: [a.strip() for a in axs.split(',') if a.strip()] for name, axs in matches}
no_axioms = re.findall(r"'([^']+)' does not depend on any axioms", audit_text)
found.update({name: [] for name in no_axioms})
if len(matches) + len(no_axioms) != len(expected_declarations) or set(found) != set(expected_declarations):
    raise RuntimeError('Incomplete or duplicate transitive axiom audit')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
if any(set(axioms) - allowed for axioms in found.values()):
    raise RuntimeError('Unapproved transitive axiom')
for row in targets:
    if sha(source_paths[row['module']]) != row['source_sha256']:
        raise RuntimeError('Source changed during verification: ' + row['module'])
if sha(audit_path) != audit_hash or sha(manifest_path) != manifest_hash or sha(__file__) != runner_hash:
    raise RuntimeError('Validation input changed during verification')
if sha(provider_source) != provider['source_sha256']:
    raise RuntimeError('Provider source changed during verification')
providers_after = imported_providers()
if providers_after != providers_before or sha(numeric) != EXPECTED_F073:
    raise RuntimeError('Imported provider changed during verification')
for row in results:
    name = row['module'].split('.')[-1]
    if row['objects'] != {p.name: sha(p) for p in sorted((LIB / 'ImbalancedChen').glob(name + '.olean*'))}:
        raise RuntimeError('Target object changed during verification')

report = {
    'status': 'VERIFIED',
    'proof_state': 'DEPENDENCY_AUDITED',
    'started_at_utc': started_at,
    'completed_at_utc': datetime.now(timezone.utc).isoformat(),
    'anchor_commit': manifest['anchor_commit'],
    'branch': manifest['branch'],
    'manuscript_commit': manifest['manuscript_commit'],
    'source_sections': ['coef:tensor-identity', 'coef:collision'],
    'locked_formulas': ['F072', 'F043', 'F075'],
    'new_whole_locked_formula_closures': 0,
    'new_modules': 6,
    'existing_modules_strictly_revalidated': 2,
    'lean_version': subprocess.check_output([LEAN, '--version'], text=True).strip(),
    'lean_sha256': sha(LEAN), 'leanchecker_sha256': sha(CHECKER),
    'mathlib_revision': mathlib_revision,
    'lean_path': env['LEAN_PATH'], 'flags': FLAGS, 'targets': results,
    'audit': dict(**audit_record, source_sha256=audit_hash,
                  declaration_count=len(expected_declarations),
                  declarations=expected_declarations, axioms=found),
    'source_manifest_sha256': manifest_hash,
    'validation_runner_sha256': runner_hash,
    'direct_imported_providers': providers_after,
    'unchanged_recompiled_provider': dict(**provider, **providers_after[provider['module']]),
    'reused_F073_Final_sha256': sha(numeric),
    'scope': 'Fresh exact-source strict builds, independent target-module replays and transitive axiom audit. Imported providers reused by object hash; no full transitive source rebuild or F073 numerical rerun. Actual single-cell collision deletion is paid with existing owner geometry; no whole locked-formula closure.',
    'open_obligations': [
        'sum the paid collision error across all actual cells and atoms',
        'actual W selector admission with original parameter instantiation',
        'full smooth amplitude and HB/Fourier/SW interfaces',
        'same-rho signed PP cancellation',
        'original W-inclusive old-policy base and complete starts estimate',
        'eight actual grouped analytic suppliers and hLower'
    ]
}
receipt_path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
print('VERIFIED_RECEIPT ' + sha(receipt_path), flush=True)
