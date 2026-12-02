from pathlib import Path
import base64
import hashlib
import json
import zipfile

stage = Path(__file__).resolve().parent
manifest = json.loads((stage / 'stage_manifest.json').read_text())
accepted = json.loads((stage / 'final_acceptance_receipt.json').read_text())
jobs = json.loads((stage / 'accepted_job_metadata.json').read_text())
assert accepted['status'] == 'TARGET_ACCEPTANCE_PASSED'
assert accepted['fresh_replay_all_imports'] is False
files = {}

def take(source, name):
    source = Path(source)
    assert source.is_file(), str(source)
    assert name not in files
    files[name] = source.read_bytes()

take(stage / 'stage_manifest.json', 'stage_manifest.json')
take(stage / 'final_expected.json', 'final_expected.json')
take(stage / 'accepted-lean-path.txt', 'ordered_lean_path.txt')
take(stage / 'run_acceptance.py', 'scripts/run_acceptance.py')
take(stage / 'scripts_history/run_acceptance.marker_policy_v1.py',
     'scripts/historical/run_acceptance.marker_policy_v1.py')
take(stage / 'scripts_history/run_acceptance.object_lookup_v2.py',
     'scripts/historical/run_acceptance.object_lookup_v2.py')
take(stage / 'build_baseline.py', 'scripts/build_baseline.py')
take(stage / 'collect_compiler_evidence.py', 'scripts/collect_compiler_evidence.py')
take(stage / 'baseline/topological_compile_order.txt', 'baseline/topological_compile_order.txt')
baseline_all = []
for module in manifest['baseline_compile_order']:
    record = json.loads((stage / 'baseline/logs' / (module + '.pass.json')).read_text())
    assert record['exit_code'] == 0
    source = stage / 'baseline' / (module.replace('.', '/') + '.lean')
    obj = stage / 'baseline/lib' / (module.replace('.', '/') + '.olean')
    assert hashlib.sha256(source.read_bytes()).hexdigest() == record['source_sha256']
    assert hashlib.sha256(obj.read_bytes()).hexdigest() == record['object_sha256']
    baseline_all.append(record)
files['baseline/all_114_successful_compilation_receipts.json'] = (json.dumps({
    'count': len(baseline_all), 'receipts': baseline_all,
    'scope': 'Successful local compilation receipts; this is not an independent kernel replay of all dependency modules.'
}, indent=2) + '\n').encode()

overlay_receipts = {x['module']: x for x in manifest['focused_overlay_receipts'] +
                    [manifest['registered_overlay_receipt']]}
module_bindings = []
for module in accepted['independent_kernel_replay_modules']:
    if module in manifest['targets']:
        source = stage / 'edited' / (module.replace('.', '/') + '.lean')
        repository_path = manifest['source_map'][module]['path']
        kind = 'EDITED_TARGET'
    else:
        record = overlay_receipts[module]
        obj = Path(manifest['active_overlay_objects'][module])
        source = Path(record.get('source', str(obj).split('/lib/', 1)[0] + '/' + module.replace('.', '/') + '.lean'))
        repository_path = 'docs/source-only/20261129-p3b-pp-hdistribution/' + module.replace('.', '/') + '.lean'
        kind = 'EXACT_FOCUSED_SOURCE_OVERLAY'
    data = source.read_bytes()
    module_bindings.append({'module': module, 'kind': kind, 'source': str(source),
        'repository_path': repository_path, 'source_sha256': hashlib.sha256(data).hexdigest(),
        'source_git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
        'object_family': accepted['replay_target_object_families'][module]})
files['module_source_object_bindings.json'] = (json.dumps(module_bindings, indent=2) + '\n').encode()

for module in manifest['targets']:
    take(stage / 'baseline/logs' / (module + '.log'), 'baseline/' + module + '.compile.log')
    take(stage / 'baseline/logs' / (module + '.pass.json'), 'baseline/' + module + '.pass.json')
for receipt in accepted['receipts']:
    log = Path(receipt['log'])
    take(log, 'accepted_logs/' + log.name)
    take(Path(str(log) + '.receipt.json'), 'accepted_receipts/' + log.name + '.receipt.json')
for receipt in manifest['focused_overlay_receipts'] + [manifest['registered_overlay_receipt']]:
    log = Path(receipt['log'])
    take(log, 'final_overlay_compiles/' + log.name)
    take(log.with_suffix('.receipt.json'), 'final_overlay_compiles/' + log.stem + '.receipt.json')

for name in ['pan_growth_overlay_binding.json', 'distribution_import_binding.json',
             'rough_slots_overlay_binding.json']:
    take(stage / 'final-overlays' / name, 'source_bindings/' + name)
take(stage / 'remaining_93_114_missing_api_scan.json',
     'dependency_scan/remaining_93_114_missing_api_scan.json')

job_summaries = []
mixed_job_summaries = []
for job in jobs:
    task = job['task']
    assert not task['log_truncated'] and task['log_discarded_bytes'] == 0
    raw = b''.join(base64.b64decode(x) for x in job['stdout_base64_chunks'])
    assert len(raw) == task['log_bytes']
    role = job.get('evidence_role', '')
    mixed = role in ['MIXED_JOB_SUCCESSFUL_SUBSTEPS_WITH_MARKER_PARSER_FAILURE',
                     'MIXED_JOB_SUCCESSFUL_REPLAYS_WITH_OBJECT_DISCOVERY_FAILURE']
    if mixed:
        assert task['status'] == 'failed' and task['exit_code'] == 1
        if role == 'MIXED_JOB_SUCCESSFUL_SUBSTEPS_WITH_MARKER_PARSER_FAILURE':
            assert b'Missing explicit successful replay marker' in raw
            assert raw.count(b'PASS edited:') == 5
            assert b'PASS unchanged-consumer:' in raw
            assert b'PASS axioms-and-exact-phaseI-instance' in raw
            assert b'PASS kernel-replay:ImbalancedChen.P3BSmoothOuterBudget' in raw
        else:
            assert b'Could not find any oleans for: ImbalancedChen.Part3RoughAuxiliarySWChartBudget' in raw
            assert raw.count(b'PASS kernel-replay:') == 4
            assert b'RESUME_ACCEPTED kernel-replay:ImbalancedChen.P3BSmoothOuterBudget' in raw
    else:
        assert task['status'] == 'succeeded' and task['exit_code'] == 0
    name = task['job_id']
    files['jobs/' + name + '.status.json'] = (json.dumps(task, indent=2) + '\n').encode()
    files['jobs/' + name + '.stdout.log'] = raw
    summary = {'job_id': name, 'purpose': job['purpose'],
               'status': task['status'], 'exit_code': task['exit_code'],
               'elapsed_seconds': task['elapsed_seconds'],
               'peak_memory_bytes': task['peak_memory_bytes'],
               'log_bytes': len(raw), 'log_sha256': hashlib.sha256(raw).hexdigest(),
               'log_truncated': False, 'overall_job_accepted': not mixed}
    if mixed:
        summary['evidence_role'] = job['evidence_role']
        mixed_job_summaries.append(summary)
    else:
        job_summaries.append(summary)

accepted['accepted_jobs'] = job_summaries
accepted['mixed_jobs_with_successful_substeps'] = mixed_job_summaries
accepted['replay_recovery_boundary'] = 'The first mixed job completed source compilation, Audit and one replay, then failed on a non-existent success-sentence expectation. A second job reused those successful receipts and completed four additional edited-module replays before overlay object discovery failed on a valid symlink. The final job used byte-identical stage-owned ordinary overlay objects and replayed only the remaining five overlays. No successful source compilation, Audit or target replay was repeated during these recoveries.'
accepted['goal_consumer'] = 'ImbalancedChen.P3BActualRetainedModeUpperTerminal'
accepted['root_closure_state'] = 'OPEN'
accepted['new_unique_numerical_coverage'] = 0
accepted['remaining_terminal_inputs'] = ['actual hDensity', 'actual retained-mode hModes']
files['verification.json'] = (json.dumps(accepted, indent=2) + '\n').encode()
file_manifest = [{'path': name, 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}
                 for name, data in sorted(files.items())]
files['artifact_manifest.json'] = (json.dumps(file_manifest, indent=2) + '\n').encode()
archive = stage / 'compiler_evidence_bundle.zip'
with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for name, data in sorted(files.items()):
        z.writestr(name, data)
b = archive.read_bytes()
encoded = base64.b64encode(b).decode()
print(json.dumps({'kind': 'bundle_metadata', 'path': str(archive), 'bytes': len(b),
                  'sha256': hashlib.sha256(b).hexdigest(), 'files': len(files),
                  'chunks': (len(encoded) + 59999) // 60000}), flush=True)
for start in range(0, len(encoded), 60000):
    print(json.dumps({'kind': 'bundle_chunk', 'offset': start,
                      'base64': encoded[start:start + 60000]}), flush=True)
