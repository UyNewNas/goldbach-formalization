from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

stage = Path(__file__).resolve().parents[1]
manifest = json.loads((stage / 'input_manifest.json').read_text())
baseline = Path(manifest['baseline_stage'])
lean = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean'
checker = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/leanchecker'
logs = stage / 'logs'
logs.mkdir(exist_ok=True)
lib = stage / 'lib'
lib.mkdir(exist_ok=True)

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def git_blob(p):
    data = Path(p).read_bytes()
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def save(p, value):
    Path(p).write_text(json.dumps(value, indent=2) + '\n')

# Use the established namespace overlay and record every object actually linked.
# No dependency cache is removed, rewritten or bulk-copied.
reused = []
for src in sorted((baseline / 'edited/lib').rglob('*')):
    if not src.is_file():
        continue
    if not (src.name.endswith('.olean') or '.olean.' in src.name):
        continue
    rel = src.relative_to(baseline / 'edited/lib')
    dst = lib / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    if not dst.exists() and not dst.is_symlink():
        dst.symlink_to(src)
    reused.append({'module_path': str(rel), 'path': str(src),
                   'resolved_path': str(src.resolve()), 'sha256': sha(src)})
save(stage / 'reused_namespace_objects.json', reused)

old_paths = (baseline / 'accepted-lean-path.txt').read_text().strip().split(':')
assert old_paths[0] == str(baseline / 'edited/lib')
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(lib)] + old_paths[1:])
(stage / 'ordered_lean_path.txt').write_text(env['LEAN_PATH'] + '\n')

receipts = []
def run(label, cmd, source=None, obj=None, seconds=180):
    log = logs / (label + '.log')
    started = time.monotonic()
    print('START ' + label, flush=True)
    with log.open('wb') as f:
        try:
            p = subprocess.run(cmd, cwd=stage, env=env, stdout=f,
                               stderr=subprocess.STDOUT, timeout=seconds)
            code = p.returncode
        except subprocess.TimeoutExpired:
            code = 124
    rec = {'label': label, 'command': cmd, 'cwd': str(stage),
           'exit_code': code, 'elapsed_seconds': time.monotonic() - started,
           'log': str(log), 'log_bytes': log.stat().st_size,
           'log_sha256': sha(log),
           'source': str(source) if source else None,
           'source_sha256': sha(source) if source else None,
           'source_git_blob': git_blob(source) if source else None,
           'object': str(obj) if obj else None,
           'object_sha256': sha(obj) if obj and obj.exists() else None,
           'object_is_symlink': obj.is_symlink() if obj else None,
           'fresh_replay_all_imports': False}
    receipts.append(rec)
    save(log.with_suffix('.receipt.json'), rec)
    save(stage / 'verification_receipts.json', receipts)
    text = log.read_text(errors='replace')
    if code or re.search(r'declaration uses [\x27`]sorry[\x27`]', text):
        print(text[-22000:], flush=True)
        raise SystemExit(code or 1)
    print('PASS ' + label + ' seconds=' + str(round(rec['elapsed_seconds'], 3)), flush=True)
    return text

for module in manifest['target_modules']:
    data = manifest['target_sources'][module]
    src = Path(data['staged'])
    assert sha(src) == data['sha256']
    assert git_blob(src) == data['git_blob']
    dst = stage / (module.replace('.', '/') + '.lean')
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)
    obj = lib / (module.replace('.', '/') + '.olean')
    # Replace only this stage's symlink; never write through it into a cache.
    for suffix in ['', '.private', '.server']:
        p = Path(str(obj) + suffix)
        if p.is_symlink():
            p.unlink()
    run('compile_' + module, [lean, '-o', str(obj), str(dst)], dst, obj)

audit = stage / 'AuditF049.lean'
audit_obj = lib / 'AuditF049.olean'
txt = run('AuditF049', [lean, '-o', str(audit_obj), str(audit)], audit, audit_obj)
assert 'F049_DECLARATION_GRAPH_WRITTEN' in txt
for module in manifest['target_modules']:
    source = stage / (module.replace('.', '/') + '.lean')
    obj = lib / (module.replace('.', '/') + '.olean')
    txt = run('kernel_' + module, [checker, '--verbose', module], source, obj)
    assert 'replaying ' + module in txt

save(stage / 'verification.json', {
    'status': 'F049_EXISTING_SUPPLIERS_VERIFIED',
    'base_head': manifest['base_head'],
    'receipts': receipts,
    'scope': manifest['scope'],
    'strict_endpoint': 'Pending separate source and compilation',
    'new_original_formula_closures_claimed_by_this_script': 0,
    'new_numerical_coverage': 0})
print('F049_EXISTING_SUPPLIERS_VERIFIED', flush=True)
