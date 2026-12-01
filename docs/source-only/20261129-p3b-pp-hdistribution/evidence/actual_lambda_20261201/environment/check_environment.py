"""Read existing accepted overlays and cache evidence, then inspect Mathlib APIs."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

D = Path('/workspace/p3b-actual-sw-verify-20261201-94790d4')
R = D / 'repo'
O = R / '.lake/build/lib/lean'
L = Path('/workspace/toolchains/lean-4.33.0-rc1-linux/bin')
E = D / ('bidentity-environment-' + str(time.time_ns()))
E.mkdir()
PRIOR = D / 'bvariance-environment-1796113972709966615/receipt.json'
ACCEPTED = [
    D / 'bvariance-divisor_r2-1796114278928907837/receipt.json',
    D / 'bvariance-principal_composition_r1-1796114469561195454/receipt.json',
    D / 'bvariance-literal_r2-1796114679593008564/receipt.json',
]
receipt = {
    'status': 'STARTED', 'accepted_branch_head': '825c03f5bd1e2cdb64b6f04981ff9c691a3e6819',
    'evidence_dir': str(E), 'stages': [], 'source_checks': {}, 'object_checks': {},
    'prior_receipt_checks': [],
    'checker_scope': 'Read-only hash verification of accepted target objects and prior replay logs; no new replay in environment check',
}
env = dict(os.environ, PATH=str(L) + ':' + os.environ['PATH'], LEAN_NUM_THREADS='2')


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save():
    (E / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')


def run(name, command, required=True, timeout=90):
    start = time.monotonic()
    p = subprocess.run(command, cwd=R, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=timeout)
    log = E / (name + '.log')
    log.write_text(p.stdout)
    receipt['stages'].append({'stage': name, 'command': command, 'exit_code': p.returncode,
                              'elapsed_seconds': time.monotonic() - start,
                              'log': str(log), 'log_sha256': sha(log)})
    save()
    print(json.dumps({'stage': name, 'exit_code': p.returncode, 'output': p.stdout}), flush=True)
    if required:
        assert p.returncode == 0, name
    return p.stdout


try:
    prior = json.loads(PRIOR.read_text())
    assert prior['status'] == 'ACCEPTED_ENVIRONMENT_REUSABLE'
    receipt['prior_environment_receipt'] = str(PRIOR)
    receipt['prior_environment_receipt_sha256'] = sha(PRIOR)
    receipt['git_head'] = run('git-head', ['git', 'rev-parse', 'HEAD']).strip()
    assert receipt['git_head'] == '94790d4bedaccb85871c25a774d13d35d1a30a1f'
    receipt['lean_toolchain'] = (R / 'lean-toolchain').read_text().strip()
    receipt['lean_version'] = run('lean-version', [str(L / 'lean'), '--version']).strip()
    assert receipt['lean_toolchain'] == 'leanprover/lean4:v4.33.0-rc1'
    assert 'version 4.33.0-rc1' in receipt['lean_version']
    for name, path, expected in [
        ('mathlib_revision', R / '.lake/packages/mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
        ('goldbach_revision', D / 'deps/goldbach', '09b97db5764ade1246bfb77206baa1b124760958'),
    ]:
        actual = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=path, text=True).strip()
        receipt[name] = actual
        assert actual == expected, name
    for module, item in prior['source_checks'].items():
        if item['accepted_status'].startswith('COMPILED'):
            copy = dict(item)
            copy['actual'] = sha(item['path'])
            copy['matches'] = copy['actual'] == item['expected']
            assert copy['matches'], 'accepted source drift: ' + module
            receipt['source_checks'][module] = copy
    for module, item in prior['object_checks'].items():
        rel = Path(*module.split('.'))
        actual_src = sha(R / rel.with_suffix('.lean'))
        actual_obj = sha(O / rel.with_suffix('.olean'))
        assert actual_src == item['source_sha256'], 'accepted source drift: ' + module
        assert actual_obj == item['object_sha256'], 'accepted object drift: ' + module
        receipt['object_checks'][module] = dict(item)
    for path in ACCEPTED:
        old = json.loads(path.read_text())
        assert old['status'] == 'COMPILED_DEPENDENCY_AUDITED_REPLAYED' and old['exit_code'] == 0
        logs = []
        for stage in old['stages']:
            assert stage['exit_code'] == 0
            assert sha(stage['log']) == stage['log_sha256'], 'accepted log changed: ' + stage['log']
            logs.append({'stage': stage['stage'], 'log_sha256': stage['log_sha256']})
        for module, item in old['sources'].items():
            rel = Path(*module.split('.'))
            assert sha(R / rel.with_suffix('.lean')) == item['source_sha256'], module
            assert sha(O / rel.with_suffix('.olean')) == item['object_sha256'], module
            assert old['independent_kernel_replay'][module]
            assert old['normal_lake_target_passed'][module]
            assert not old['unexpected_axioms']
            receipt['source_checks'][module] = {
                'path': str(R / rel.with_suffix('.lean')), 'expected': item['source_sha256'],
                'actual': item['source_sha256'], 'matches': True,
                'accepted_status': old['status'], 'object_exists': True,
            }
            receipt['object_checks'][module] = {
                'source_sha256': item['source_sha256'], 'source_matches': True,
                'object_sha256': item['object_sha256'], 'object_matches': True,
                'accepted_receipt': str(path),
            }
        receipt['prior_receipt_checks'].append({'path': str(path), 'sha256': sha(path), 'verified_logs': logs})
    receipt['lean_path'] = prior['lean_path']
    env['LEAN_PATH'] = receipt['lean_path']
    mathlib = R / '.lake/packages/mathlib/Mathlib'
    run('smooth-api-lookup', ['grep', '-RnE', '--include=*.lean', '-m30',
        r'(def|theorem|lemma).*\b(smoothPart|roughPart|smoothNumbers|roughNumbers)|smoothPart|roughPart',
        str(mathlib)], required=False)
    run('arithmetic-api-lookup', ['grep', '-RnE', '--include=*.lean', '-m15',
        r'(theorem|lemma).*\b(mem_divisorsAntidiagonal|prod_primeFactors_pow_factorization|factorization_prod|prod_factorization|prod_filter|filter_add_filter_neg_eq)',
        str(mathlib)], required=False)
    names = [
        'Finset.sum_fiberwise_of_maps_to', 'Nat.mem_divisorsAntidiagonal',
        'Finset.sum_subset', 'Finset.sum_filter', 'Finset.sum_product',
        'Finset.sum_mul', 'Finset.mul_sum', 'Nat.prod_primeFactors_pow_factorization',
        'Nat.Prime.not_coprime_iff_dvd', 'Nat.Coprime.dvd_of_dvd_mul_right',
        'Nat.eq_of_mul_eq_mul_left', 'Nat.le_of_dvd',
        'Finsupp.prod_filter', 'Finsupp.filter_add_filter_neg_eq',
    ]
    probe = E / 'IdentitySignatureProbe.lean'
    probe.write_text('import ImbalancedChen.P3BM001LiteralLambda\n' + ''.join('#check ' + n + '\n' for n in names))
    receipt['signature_probe_source_sha256'] = sha(probe)
    run('requested-signature-probe', [str(L / 'lean'), '-j2', '-M12000', str(probe)], required=False)
    receipt['disk_free_bytes'] = shutil.disk_usage(D).free
    receipt['status'] = 'ACCEPTED_ENVIRONMENT_REUSABLE'
    receipt['exit_code'] = 0
    save()
    print(json.dumps({'status': receipt['status'], 'receipt': str(E / 'receipt.json'),
                      'disk_free_bytes': receipt['disk_free_bytes']}), flush=True)
except BaseException as error:
    receipt['status'] = 'FAILED'
    receipt['exit_code'] = 1
    receipt['error'] = str(error)
    save()
    print(json.dumps({'status': 'FAILED', 'error': str(error), 'receipt': str(E / 'receipt.json')}), flush=True)
    raise
