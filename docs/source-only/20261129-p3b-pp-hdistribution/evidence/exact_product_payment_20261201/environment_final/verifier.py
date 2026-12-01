"""Read-only recheck of the accepted B Cauchy and earlier source/object evidence on P2."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

D = Path('/workspace/p3b-actual-sw-verify-20261201-94790d4')
R = D / 'repo'
O = R / '.lake/build/lib/lean'
L = Path('/workspace/toolchains/lean-4.33.0-rc1-linux/bin')
C = json.loads(Path(sys.argv[1]).read_text())
E = D / ('bpayment-environment-' + str(time.time_ns()))
E.mkdir()
(E / 'input_config.json').write_text(json.dumps(C, indent=2) + '\n')
(E / 'verifier.py').write_bytes(Path(__file__).read_bytes())
receipt = {'status': 'STARTED', 'accepted_branch_head': C['accepted_branch_head'],
           'evidence_dir': str(E), 'input_config_sha256': hashlib.sha256((E / 'input_config.json').read_bytes()).hexdigest(),
           'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           'stages': [], 'source_checks': {},
           'object_checks': {}, 'object_artifact_checks': {}, 'prior_receipt_checks': [],
           'checker_scope': 'Read-only hash verification of accepted sources, target objects and prior evidence; no new kernel replay in environment check'}
started = time.monotonic()

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def save():
    receipt['elapsed_seconds'] = round(time.monotonic() - started, 3)
    (E / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')

def run(name, command, cwd=R):
    now = time.monotonic()
    p = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=30)
    log = E / (name + '.log')
    log.write_text(p.stdout)
    receipt['stages'].append({'stage': name, 'command': command, 'cwd': str(cwd),
        'exit_code': p.returncode, 'elapsed_seconds': round(time.monotonic()-now, 3),
        'log': str(log), 'log_sha256': sha(log)})
    save()
    assert p.returncode == 0, name + ': ' + p.stdout
    return p.stdout.strip()

def check_module(module, source, obj=None, accepted_status='COMPILED_DEPENDENCY_AUDITED_REPLAYED', reference=None):
    rel = Path(*module.split('.'))
    path = R / rel.with_suffix('.lean')
    actual = sha(path)
    receipt['source_checks'][module] = {'path': str(path), 'expected': source,
        'actual': actual, 'matches': actual == source, 'accepted_status': accepted_status,
        'object_exists': (O / rel.with_suffix('.olean')).is_file()}
    assert actual == source, 'source mismatch: ' + module
    if obj:
        actual_object = sha(O / rel.with_suffix('.olean'))
        receipt['object_checks'][module] = {'source_sha256': source, 'source_matches': True,
            'object_sha256': obj, 'object_matches': actual_object == obj, 'accepted_receipt': reference}
        assert actual_object == obj, 'object mismatch: ' + module

try:
    prior_path = Path(C['prior_environment_receipt'])
    assert sha(prior_path) == C['prior_environment_receipt_sha256']
    prior = json.loads(prior_path.read_text())
    assert prior['status'] == 'ACCEPTED_ENVIRONMENT_REUSABLE'
    receipt['prior_environment_receipt'] = str(prior_path)
    receipt['prior_environment_receipt_sha256'] = sha(prior_path)
    receipt['git_head'] = run('git-head', ['git', 'rev-parse', 'HEAD'])
    assert receipt['git_head'] == C['expected_worktree_head']
    run('git-worktree-status', ['git', 'status', '--short'])
    run('git-local-refs', ['git', 'for-each-ref', '--format=%(refname) %(objectname)'])
    # Remote URLs are kept in the evidence without exposing embedded credentials.
    remotes = run('git-remote-names', ['git', 'remote']).splitlines()
    receipt['git_remote_names'] = remotes
    urls = subprocess.check_output(['git', 'remote', 'get-url', '--all', 'origin'], cwd=R, text=True) if 'origin' in remotes else ''
    from urllib.parse import urlsplit, urlunsplit
    sanitized = []
    for url in urls.splitlines():
        parts = urlsplit(url)
        sanitized.append(urlunsplit((parts.scheme, parts.hostname or parts.netloc, parts.path, '', '')) if parts.scheme else url)
    receipt['git_remote_origin_sanitized'] = sanitized
    receipt['lean_version'] = run('lean-version', [str(L / 'lean'), '--version'])
    receipt['lean_toolchain'] = (R / 'lean-toolchain').read_text().strip()
    assert receipt['lean_toolchain'] == 'leanprover/lean4:v4.33.0-rc1'
    assert 'version 4.33.0-rc1' in receipt['lean_version']
    for key, repo, expected in [
        ('mathlib_revision', R / '.lake/packages/mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
        ('goldbach_revision', D / 'deps/goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
        receipt[key] = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
        assert receipt[key] == expected
    receipt['lean_path'] = prior['lean_path']
    for module, item in prior['source_checks'].items():
        if item['accepted_status'].startswith('COMPILED'):
            obj = prior['object_checks'].get(module, {})
            check_module(module, item['expected'], obj.get('object_sha256'),
                         item['accepted_status'], obj.get('accepted_receipt'))
    for module, item in prior['object_checks'].items():
        if module not in receipt['object_checks']:
            check_module(module, item['source_sha256'], item['object_sha256'], reference=item['accepted_receipt'])
    for item in C['accepted_receipts']:
        path = Path(item['path'])
        assert sha(path) == item['sha256'], 'prior receipt digest: ' + str(path)
        accepted = json.loads(path.read_text())
        assert accepted['status'] == 'COMPILED_DEPENDENCY_AUDITED_REPLAYED'
        assert accepted['exit_code'] == 0 and not accepted['unexpected_axioms']
        stages = []
        for stage in accepted['stages']:
            assert stage['exit_code'] == 0 and sha(stage['log']) == stage['log_sha256']
            stages.append({'stage': stage['stage'], 'log_sha256': stage['log_sha256']})
        for module, source in accepted['sources'].items():
            assert accepted['independent_kernel_replay'][module]
            assert accepted['normal_lake_target_passed'][module]
            snapshot = path.parent / 'sources' / Path(*module.split('.')).with_suffix('.lean')
            assert sha(snapshot) == source['source_sha256']
            check_module(module, source['source_sha256'], source['object_sha256'], reference=str(path))
            for suffix, artifact in source.get('object_artifacts', {}).items():
                assert sha(artifact['path']) == artifact['sha256'], 'accepted object artifact mismatch: ' + artifact['path']
                receipt['object_artifact_checks'][artifact['path']] = {'module': module, 'suffix': suffix, 'sha256': artifact['sha256'], 'matches': True}
        receipt['prior_receipt_checks'].append({'path': str(path), 'sha256': sha(path), 'verified_logs': stages})
    receipt['prior_environment_chain_checks'] = []
    for item in C.get('prior_environment_chain', []):
        path = Path(item['path'])
        assert sha(path) == item['sha256'], 'environment-chain receipt mismatch: ' + str(path)
        old = json.loads(path.read_text())
        assert old['status'] == 'ACCEPTED_ENVIRONMENT_REUSABLE'
        for stage in old['stages']:
            assert sha(stage['log']) == stage['log_sha256'], 'environment-chain log mismatch'
        receipt['prior_environment_chain_checks'].append({'path': str(path), 'sha256': sha(path), 'stage_log_hashes_checked': len(old['stages'])})
    receipt['baseline_receipt_checks'] = []
    for item in C.get('baseline_receipts', []):
        raw = item['receipt_text'].encode()
        assert hashlib.sha256(raw).hexdigest() == item['sha256']
        old = json.loads(raw)
        assert old['status'] == 'COMPILED_DEPENDENCY_AUDITED_REPLAYED'
        assert old['exit_code'] == 0 and not old['unexpected_axioms']
        snapshot = E / 'baseline_receipts' / item['name']
        snapshot.parent.mkdir(exist_ok=True)
        snapshot.write_bytes(raw)
        for stage in old['stages']:
            assert stage['exit_code'] == 0 and sha(stage['log']) == stage['log_sha256']
        for module, source in old['sources'].items():
            check_module(module, source['source_sha256'], source.get('object_sha256'),
                accepted_status='COMPILED_DEPENDENCY_AUDITED_REPLAYED' if source.get('object_sha256') else 'HISTORICAL_SOURCE_SNAPSHOT_HASH_ONLY', reference=item['local_path'])
        receipt['baseline_receipt_checks'].append({'snapshot': str(snapshot), 'sha256': sha(snapshot), 'stage_log_hashes_checked': len(old['stages']), 'accepted_replay_scope': old['independent_kernel_replay'], 'normal_lake_target_passed': old['normal_lake_target_passed']})
    receipt['dependency_source_binding'] = C['dependency_source_binding']
    assert sha(R / 'ImbalancedChen/Part3ComplexDispersion.lean') == C['dependency_source_binding']['compiled_audit_source_sha256']
    receipt['disk_free_bytes'] = shutil.disk_usage(D).free
    receipt['status'] = 'ACCEPTED_ENVIRONMENT_REUSABLE'
    receipt['exit_code'] = 0
except BaseException as error:
    receipt['status'] = 'FAILED'
    receipt['exit_code'] = 1
    receipt['error'] = str(error)
    raise
finally:
    save()
    print(json.dumps({'status': receipt['status'], 'receipt': str(E / 'receipt.json'),
          'checked_sources': len(receipt['source_checks']), 'checked_objects': len(receipt['object_checks']),
          'error': receipt.get('error')}), flush=True)
