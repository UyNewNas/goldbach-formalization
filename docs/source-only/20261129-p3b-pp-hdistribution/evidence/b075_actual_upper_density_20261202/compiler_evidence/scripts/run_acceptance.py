from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

stage = Path(__file__).resolve().parent
manifest = json.loads((stage / 'stage_manifest.json').read_text())
expected = json.loads((stage / 'final_expected.json').read_text())
lean = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean'
checker = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/leanchecker'
targets = manifest['targets']
expected_sources = {'ImbalancedChen.' + x['name'][:-5]: x for x in expected['uploads']}
edited = stage / 'edited'
logs = edited / 'logs'
logs.mkdir(parents=True, exist_ok=True)

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + '\n')

def object_family(path):
    if path is None:
        return None
    path = Path(path)
    files = []
    for entry in sorted(path.parent.glob(path.name + '*')):
        if entry.is_file():
            files.append({'path': str(entry), 'resolved_path': str(entry.resolve()),
                          'suffix': entry.name[len(path.name):],
                          'bytes': entry.stat().st_size, 'sha256': sha(entry),
                          'is_symlink': entry.is_symlink()})
    return {'files': files,
            'private_companion_present': Path(str(path) + '.private').is_file(),
            'server_companion_present': Path(str(path) + '.server').is_file()}

# Every original target must have actually passed before the edited sources run.
baseline_receipts = []
for module in targets:
    receipt = json.loads((stage / 'baseline/logs' / (module + '.pass.json')).read_text())
    source = stage / 'baseline' / (module.replace('.', '/') + '.lean')
    obj = stage / 'baseline/lib' / (module.replace('.', '/') + '.olean')
    assert receipt['exit_code'] == 0
    assert receipt['source_sha256'] == sha(source) == manifest['source_map'][module]['sha256']
    assert receipt['object_sha256'] == sha(obj)
    baseline_receipts.append(dict(
        receipt, source=str(source), object=str(obj),
        source_repository_path=manifest['source_map'][module]['path'],
        source_git_blob=manifest['source_map'][module]['git_blob'],
        source_commit=manifest['head']))

# Lean resolves a namespace in its first matching root. Build an exact overlay,
# keeping all five edited objects as owned outputs, never links to baseline.
for module in manifest['baseline_slim_closure_order']:
    if module in targets:
        continue
    rel = module.replace('.', '/') + '.olean'
    source = stage / 'baseline/lib' / rel
    assert source.is_file(), str(source)
    out = edited / 'lib' / rel
    out.parent.mkdir(parents=True, exist_ok=True)
    for suffix in ['', '.private', '.server']:
        src = Path(str(source) + suffix)
        dst = Path(str(out) + suffix)
        if not src.is_file():
            continue
        if dst.is_symlink():
            assert os.readlink(dst) == str(src)
        elif dst.exists():
            assert module in manifest['active_overlay_objects']
            assert sha(dst) == sha(src), 'Materialized overlay changed: ' + str(dst)
        else:
            dst.symlink_to(src)

env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(edited / 'lib')] + manifest['external_lean_paths'])
(stage / 'accepted-lean-path.txt').write_text(env['LEAN_PATH'] + '\n')
overlay_objects = {q: {'path': p, 'sha256': sha(p)}
                   for q, p in manifest['active_overlay_objects'].items()}
results = []
resume_replays = '--resume-replays' in sys.argv[1:]

def run(label, command, cwd, log, source=None, output=None, seconds=180):
    receipt_path = Path(str(log) + '.receipt.json')
    if resume_replays and receipt_path.is_file():
        prior = json.loads(receipt_path.read_text())
        assert prior['exit_code'] == 0
        assert prior['command'] == command and prior['cwd'] == str(cwd)
        assert prior['source_sha256'] == (sha(source) if source else None)
        assert prior['object_sha256'] == (sha(output) if output else None)
        assert prior['exact_overlay_objects'] == overlay_objects
        assert log.stat().st_size == prior['log_bytes']
        results.append(dict(prior, resumed_from_successful_receipt=True,
                            object_family=object_family(output)))
        print('RESUME_ACCEPTED ' + label, flush=True)
        return log.read_text(errors='replace')
    started = time.monotonic()
    print('START ' + label, flush=True)
    with log.open('wb') as stream:
        try:
            child = subprocess.run(command, cwd=cwd, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, timeout=seconds)
            exit_code = child.returncode
        except subprocess.TimeoutExpired:
            exit_code = 124
    receipt = {'label': label, 'command': command, 'cwd': str(cwd),
               'exit_code': exit_code, 'elapsed_seconds': time.monotonic() - started,
               'log': str(log), 'log_bytes': log.stat().st_size,
               'source': str(source) if source else None,
               'source_sha256': sha(source) if source else None,
               'object': str(output) if output else None,
               'object_sha256': sha(output) if output and output.is_file() else None,
               'object_family': object_family(output),
               'exact_overlay_objects': overlay_objects,
               'fresh_replay_all_imports': False}
    write_json(Path(str(log) + '.receipt.json'), receipt)
    results.append(receipt)
    text = log.read_text(errors='replace')
    if exit_code or re.search(r"declaration uses ['`]sorry['`]", text):
        print('FAIL ' + label + ' exit=' + str(exit_code), flush=True)
        print(text[-18000:], flush=True)
        raise SystemExit(exit_code or 1)
    print('PASS ' + label + ' seconds=' + str(round(receipt['elapsed_seconds'], 3)), flush=True)
    return text

for module in targets:
    rel = module.replace('.', '/')
    source = edited / (rel + '.lean')
    target = edited / 'lib' / (rel + '.olean')
    assert sha(source) == expected_sources[module]['sha256']
    assert source.stat().st_size == expected_sources[module]['bytes']
    assert not target.is_symlink(), 'Never overwrite a baseline object through a link'
    run('edited:' + module,
        [lean, '-o', str(target.relative_to(edited)), str(source.relative_to(edited))],
        edited, logs / (module + '.compile.log'), source, target)

consumer = manifest['extra_unchanged_consumer']
rel = consumer.replace('.', '/')
original = stage / 'baseline' / (rel + '.lean')
assert sha(original) == manifest['source_map'][consumer]['sha256']
source = edited / (rel + '.lean')
if source.exists():
    assert source.read_bytes() == original.read_bytes()
else:
    source.write_bytes(original.read_bytes())
target = edited / 'lib' / (rel + '.olean')
assert not target.is_symlink()
run('unchanged-consumer:' + consumer,
    [lean, '-o', str(target.relative_to(edited)), str(source.relative_to(edited))],
    edited, logs / (consumer + '.compile.log'), source, target)

audit = stage / 'AuditPhaseIUpper.lean'
assert sha(audit) == expected['audit_sha256']
audit_dir = stage / 'audit'
audit_dir.mkdir(exist_ok=True)
audit_obj = audit_dir / 'AuditPhaseIUpper.olean'
audit_text = run('axioms-and-exact-phaseI-instance',
                 [lean, '-o', 'audit/AuditPhaseIUpper.olean', 'AuditPhaseIUpper.lean'],
                 stage, audit_dir / 'AuditPhaseIUpper.log', audit, audit_obj)
print(audit_text, flush=True)
axiom_lists = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', audit_text, re.S)
empty_lists = audit_text.count('does not depend on any axioms')
assert len(axiom_lists) + empty_lists == 11, 'Expected eleven explicit axiom reports'
axioms = sorted({x.strip() for group in axiom_lists for x in group.split(',') if x.strip()})
unexpected = [x for x in axioms if x not in ['propext', 'Classical.choice', 'Quot.sound']]
assert not unexpected, 'Unexpected axioms: ' + repr(unexpected)

replay_modules = list(dict.fromkeys(
    targets + [x['module'] for x in manifest['focused_overlay_receipts']] +
    [manifest['registered_overlay_receipt']['module']]))
for module in replay_modules:
    target = edited / 'lib' / (module.replace('.', '/') + '.olean')
    text = run('kernel-replay:' + module, [checker, '--verbose', module], edited,
               logs / (module + '.kernel.log'), output=target, seconds=240)
    assert 'replaying ' + module in text.splitlines(), 'Missing exact named-module replay marker'

final = {'status': 'TARGET_ACCEPTANCE_PASSED',
         'compile_status': 'COMPILED_LOCAL',
         'target_axiom_audit_status': 'TARGET_AXIOM_AUDITED',
         'module_replay_status': 'MODULE_KERNEL_REPLAY_PASS',
         'project_head': manifest['head'],
         'baseline_targets': baseline_receipts, 'edited_target_source_bindings': expected,
         'compiled_edited_targets': targets, 'unchanged_consumer': consumer,
         'exact_overlay_objects': overlay_objects,
         'registered_overlay_receipt': manifest['registered_overlay_receipt'],
         'focused_overlay_receipts': manifest['focused_overlay_receipts'],
         'axiom_report_count': 11, 'axioms_union': axioms, 'unexpected_axioms': unexpected,
         'independent_kernel_replay_modules': replay_modules,
         'kernel_replay_success_policy': 'Pinned leanchecker --verbose prints replaying followed by the exact module name and exits 0. This toolchain does not print a passed kernel checking sentence.',
         'fresh_replay_all_imports': False, 'ordered_lean_path': env['LEAN_PATH'].split(':'),
         'source_import_graph_project_module_count': len(manifest['baseline_slim_closure_order']),
         'replay_target_object_families': {q: object_family(edited / 'lib' / (q.replace('.', '/') + '.olean')) for q in replay_modules},
         'overlay_object_materialization': manifest.get('overlay_object_materialization'),
         'imported_environment_scope': 'Only the exact named targets were compiled/audited/replayed. Cached imported objects are identified by paths and hashes; adjacent source agreement is not a build-receipt binding, and the complete source import graph is not claimed freshly audited or replayed.',
         'receipts': results, 'new_closed_frozen_formulas': 0,
         'mathematical_status': 'Conditional actual upper interface and exact Phase-I instance; hDensity and hModes remain hypotheses; no full SW parent or unconditional manuscript root closure is claimed.'}
write_json(stage / 'final_acceptance_receipt.json', final)
print(json.dumps({'status': final['status'], 'compiled_edited_count': len(targets),
                  'compile_status': final['compile_status'],
                  'target_axiom_audit_status': final['target_axiom_audit_status'],
                  'module_replay_status': final['module_replay_status'],
                  'unchanged_consumer': consumer, 'axiom_report_count': 11,
                  'axioms_union': axioms, 'kernel_replay_count': len(replay_modules),
                  'fresh_replay_all_imports': False,
                  'receipt': str(stage / 'final_acceptance_receipt.json')}), flush=True)
