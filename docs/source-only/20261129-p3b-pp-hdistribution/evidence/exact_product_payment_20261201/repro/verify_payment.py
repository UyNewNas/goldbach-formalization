"""P2 target verifier: exact overlay sources, named axioms, target replay, Lake gate.

This does not claim --fresh replay of transitive imports.  The caller supplies a
JSON config with exact source texts and hashes and keeps each attempt's evidence.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

D = Path('/workspace/p3b-actual-sw-verify-20261201-94790d4')
R = D / 'repo'
O = R / '.lake/build/lib/lean'
L = Path('/workspace/toolchains/lean-4.33.0-rc1-linux/bin')
CONFIG = json.loads(Path(sys.argv[1]).read_text())
E = D / ('bpayment-' + CONFIG['attempt'] + '-' + str(time.time_ns()))
E.mkdir()
(E / 'input_config.json').write_text(json.dumps(CONFIG, indent=2, ensure_ascii=False) + '\n')
(E / 'verifier.py').write_bytes(Path(__file__).read_bytes())
started = time.monotonic()
receipt = {
    'status': 'STARTED',
    'attempt': CONFIG['attempt'],
    'accepted_branch_head': CONFIG['accepted_branch_head'],
    'accepted_environment_receipt': CONFIG['accepted_environment_receipt'],
    'accepted_environment_receipt_sha256': CONFIG['accepted_environment_receipt_sha256'],
    'input_config_sha256': hashlib.sha256((E / 'input_config.json').read_bytes()).hexdigest(),
    'verifier_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'evidence_dir': str(E),
    'stages': [], 'sources': {}, 'axioms': {}, 'unexpected_axioms': {},
    'independent_kernel_replay': {}, 'normal_lake_target_passed': {},
    'checker_scope': 'target module replay over pinned imports, without --fresh',
}
env = dict(os.environ, PATH=str(L) + ':' + os.environ['PATH'], LEAN_NUM_THREADS='2')


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def emit(value):
    print(json.dumps(value, ensure_ascii=False), flush=True)


def save():
    receipt['elapsed_seconds'] = round(time.monotonic() - started, 3)
    (E / 'receipt.json').write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + '\n')


def run(name, command, limit=180):
    emit({'stage': name, 'status': 'RUNNING', 'command': command})
    now = time.monotonic()
    try:
        p = subprocess.run(command, cwd=R, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=limit)
        output, code = p.stdout, p.returncode
    except subprocess.TimeoutExpired as error:
        output, code = error.stdout or '', 124
        if isinstance(output, bytes):
            output = output.decode('utf-8', 'replace')
    log = E / (name + '.log')
    log.write_text(output)
    item = {'stage': name, 'command': command, 'exit_code': code,
            'elapsed_seconds': round(time.monotonic() - now, 3),
            'log': str(log), 'log_sha256': sha(log)}
    receipt['stages'].append(item)
    save()
    if output:
        print(output, flush=True)
    emit(item)
    if code:
        raise RuntimeError(name + ' failed with exit ' + str(code))
    return output


def screen_source(text):
    """Text screen only; named axiom closure and replay are separate checks."""
    result = []
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                result.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif in_string:
            if text[i] == '\\':
                i += 2
            elif text[i] == '"':
                in_string = False
                i += 1
            else:
                result.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text.startswith('/-', i):
            depth = 1
            i += 2
        elif text[i] == '"':
            in_string = True
            i += 1
        else:
            result.append(text[i])
            i += 1
    clean = ''.join(result)
    return [{'token': match.group(), 'line': clean[:match.start()].count('\n') + 1}
            for match in re.finditer(r'\b(?:axiom|sorry|admit|native_decide|unsafe)\b', clean)]


def check_accepted(prior):
    checked = []
    for module, item in prior['source_checks'].items():
        assert sha(item['path']) == item['expected'], 'accepted source changed: ' + module
        checked.append(module)
    for module, item in prior['object_checks'].items():
        rel = Path(*module.split('.'))
        assert sha(R / rel.with_suffix('.lean')) == item['source_sha256'], module
        assert sha(O / rel.with_suffix('.olean')) == item['object_sha256'], module
    for path, item in prior.get('object_artifact_checks', {}).items():
        assert sha(path) == item['sha256'], 'accepted object artifact changed: ' + path
    return checked


def audit_target(target):
    module = target['module']
    declarations = target['audit_declarations']
    assert declarations, 'empty named declaration audit: ' + module
    audit = R / ('Audit_BPayment_' + module.rsplit('.', 1)[1] + '.lean')
    audit.write_text('import ' + module + '\n' + ''.join('#print axioms ' + d + '\n' for d in declarations))
    output = run('axioms-' + module, [str(L / 'lean'), '-j2', '-M12000', audit.name])
    found = {d: sorted(a.strip() for a in axs.split(',') if a.strip())
             for d, axs in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output, re.S)}
    for declaration in declarations:
        assert declaration in found, 'missing #print axioms output: ' + declaration
    receipt['axioms'].update(found)
    unexpected = {d: sorted(set(a) - {'propext', 'Classical.choice', 'Quot.sound'})
                  for d, a in found.items() if set(a) - {'propext', 'Classical.choice', 'Quot.sound'}}
    receipt['unexpected_axioms'].update(unexpected)
    save()
    assert not unexpected, 'unapproved axiom closure: ' + repr(unexpected)
    run('replay-' + module, [str(L / 'leanchecker'), '--verbose', module])
    receipt['independent_kernel_replay'][module] = True
    save()
    run('normal-lake-target-' + module,
        [str(L / 'lake'), 'env', 'lean', '-j2', '-M12000', target['path']])
    receipt['normal_lake_target_passed'][module] = True
    save()


try:
    assert sha(CONFIG['accepted_environment_receipt']) == CONFIG['accepted_environment_receipt_sha256'], 'environment receipt digest mismatch'
    prior = json.loads(Path(CONFIG['accepted_environment_receipt']).read_text())
    assert prior['status'] == 'ACCEPTED_ENVIRONMENT_REUSABLE'
    receipt['worktree_git_head'] = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=R, text=True).strip()
    assert receipt['worktree_git_head'] == prior['git_head'], 'worktree HEAD drift'
    receipt['lean_version'] = run('lean-version', [str(L / 'lean'), '--version'], 30).strip()
    receipt['lean_toolchain'] = (R / 'lean-toolchain').read_text().strip()
    assert receipt['lean_toolchain'] == 'leanprover/lean4:v4.33.0-rc1'
    assert 'version 4.33.0-rc1' in receipt['lean_version']
    for key, repo, expected in [
        ('mathlib_revision', R / '.lake/packages/mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
        ('goldbach_revision', D / 'deps/goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
        receipt[key] = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
        assert receipt[key] == expected, key
    receipt['accepted_sources_unchanged_before'] = check_accepted(prior)
    env['LEAN_PATH'] = prior['lean_path']
    receipt['lean_path'] = env['LEAN_PATH']
    for dependency in CONFIG.get('compiled_dependencies', []):
        module = dependency['module']
        rel = Path(*module.split('.'))
        assert sha(dependency['accepted_receipt']) == dependency['accepted_receipt_sha256'], 'dependency receipt mismatch: ' + module
        accepted = json.loads(Path(dependency['accepted_receipt']).read_text())
        assert accepted['status'] == 'COMPILED_DEPENDENCY_AUDITED_REPLAYED', 'dependency not fully audited: ' + module
        assert accepted['sources'][module]['source_sha256'] == dependency['source_sha256'], 'dependency source receipt mismatch: ' + module
        assert accepted['sources'][module]['object_sha256'] == dependency['object_sha256'], 'dependency object receipt mismatch: ' + module
        assert sha(R / rel.with_suffix('.lean')) == dependency['source_sha256'], 'dependency source mismatch: ' + module
        assert sha(O / rel.with_suffix('.olean')) == dependency['object_sha256'], 'dependency object mismatch: ' + module
    receipt['compiled_dependencies'] = CONFIG.get('compiled_dependencies', [])
    accepted_modules = (set(prior['object_checks']) | set(receipt['accepted_sources_unchanged_before'])
                        | {d['module'] for d in receipt['compiled_dependencies']})
    for target in CONFIG['targets']:
        module = target['module']
        assert module.startswith('ImbalancedChen.') and re.fullmatch(r'[A-Za-z0-9_.]+', module), module
        assert module not in accepted_modules, 'refuse to overwrite accepted source: ' + module
        assert target['path'] == '/'.join(module.split('.')) + '.lean', 'module/path mismatch'
        src = R / target['path']
        data = target['source_text'].encode()
        assert hashlib.sha256(data).hexdigest() == target['source_sha256'], 'input source digest mismatch: ' + module
        forbidden = screen_source(target['source_text'])
        receipt['sources'][module] = {'path': str(src), 'source_sha256': target['source_sha256'],
                                      'forbidden_source_tokens': forbidden,
                                      'audit_declarations': target['audit_declarations']}
        save()
        assert not forbidden, 'forbidden source tokens in ' + module + ': ' + repr(forbidden)
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(data)
        snapshot = E / 'sources' / target['path']
        snapshot.parent.mkdir(parents=True, exist_ok=True)
        snapshot.write_bytes(data)
    for target in CONFIG['targets']:
        module = target['module']
        src = R / target['path']
        out = O / Path(*module.split('.')).with_suffix('.olean')
        assert sha(src) == target['source_sha256'], 'source drift before compile: ' + module
        out.parent.mkdir(parents=True, exist_ok=True)
        for suffix in ['', '.private', '.server']:
            previous = Path(str(out) + suffix)
            if previous.exists() or previous.is_symlink():
                previous.unlink()
        run('compile-' + module, [str(L / 'lean'), '-j2', '-M12000', '-o', str(out), target['path']],
            target.get('compile_timeout_seconds', 180))
        assert out.is_file() and sha(src) == target['source_sha256'], 'missing output or source drift: ' + module
        receipt['sources'][module]['object_sha256'] = sha(out)
        receipt['sources'][module]['object_bytes'] = out.stat().st_size
        receipt['sources'][module]['object_artifacts'] = {suffix or '.olean': {'path': str(Path(str(out) + suffix)), 'sha256': sha(Path(str(out) + suffix)), 'bytes': Path(str(out) + suffix).stat().st_size} for suffix in ['', '.private', '.server'] if Path(str(out) + suffix).is_file()}
        save()
        audit_target(target)
        assert sha(src) == target['source_sha256'], 'source drift after audit: ' + module
        assert sha(out) == receipt['sources'][module]['object_sha256'], 'object drift after audit: ' + module
    receipt['accepted_sources_unchanged_after'] = check_accepted(prior)
    receipt['status'] = 'COMPILED_DEPENDENCY_AUDITED_REPLAYED'
    receipt['exit_code'] = 0
    save()
    emit({'status': receipt['status'], 'receipt': str(E / 'receipt.json'), 'unexpected_axioms': receipt['unexpected_axioms']})
except BaseException as error:
    receipt['status'] = 'FAILED'
    receipt['exit_code'] = 1
    receipt['error'] = str(error)
    save()
    emit({'status': 'FAILED', 'error': str(error), 'receipt': str(E / 'receipt.json')})
    raise
