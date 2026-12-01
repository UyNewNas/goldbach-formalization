"""Independent local integrity audit of the compiler's exact-source receipts.

This checks evidence integrity and named acceptance gates; it is not a Lean
compiler or a fresh replay of imported modules.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / 'evidence'
FINAL = {
    'P3BM001ExactProductPartition': 'partition_r1',
    'P3BM001ResidueSubpower': 'residue_r2',
    'P3BM001ExactProductPayment': 'payment_r1',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_and_strings(source):
    result, i, depth, quoted = [], 0, 0, False
    while i < len(source):
        if depth:
            if source.startswith('/-', i):
                depth += 1
                i += 2
            elif source.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                result.append('\n' if source[i] == '\n' else ' ')
                i += 1
        elif quoted:
            if source[i] == '\\':
                i += 2
            elif source[i] == '"':
                quoted = False
                i += 1
            else:
                result.append('\n' if source[i] == '\n' else ' ')
                i += 1
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
        elif source.startswith('/-', i):
            depth, i = 1, i + 2
        elif source[i] == '"':
            quoted, i = True, i + 1
        else:
            result.append(source[i])
            i += 1
    return ''.join(result)


report = {'status': 'STARTED', 'scope': 'local exact-source and receipt integrity',
          'all_receipts': [], 'final_modules': {}, 'total_public_declarations': 0}
for receipt_path in sorted(EVIDENCE.glob('*/receipt.json')):
    receipt = json.loads(receipt_path.read_text())
    directory = receipt_path.parent
    for stage in receipt.get('stages', []):
        if 'log_sha256' not in stage:
            continue
        log = directory / Path(stage['log']).name
        assert log.is_file(), (receipt_path, log)
        assert digest(log) == stage['log_sha256'], (receipt_path, log, 'stage hash')
    for module, item in receipt.get('sources', {}).items():
        snapshot = directory / 'sources' / Path(*module.split('.')).with_suffix('.lean')
        assert digest(snapshot) == item['source_sha256'], (module, 'snapshot')
    report['all_receipts'].append({'path': str(receipt_path.relative_to(ROOT)),
                                   'sha256': digest(receipt_path), 'status': receipt['status']})

for short, attempt in FINAL.items():
    module = 'ImbalancedChen.' + short
    directory = EVIDENCE / attempt
    receipt = json.loads((directory / 'receipt.json').read_text())
    assert receipt['status'] == 'COMPILED_DEPENDENCY_AUDITED_REPLAYED', (short, receipt['status'])
    source = ROOT / 'ImbalancedChen' / (short + '.lean')
    item = receipt['sources'][module]
    assert digest(source) == item['source_sha256'], (short, 'current source drift')
    clean = strip_comments_and_strings(source.read_text())
    forbidden = re.findall(r'\b(?:axiom|sorry|admit|native_decide|unsafe)\b', clean)
    assert not forbidden, (short, forbidden)
    declarations = re.findall(r'^(theorem|def)\s+([\w.]+)', clean, re.M)
    prefix = 'ImbalancedChen.Part3.M001.'
    expected = {prefix + name for _, name in declarations}
    assert expected == set(item['audit_declarations']), (short, 'public declaration coverage')
    for name in expected:
        assert name in receipt['axioms'], (short, 'missing axiom output', name)
        assert not set(receipt['axioms'][name]) - ALLOWED, (name, receipt['axioms'][name])
    assert not receipt['unexpected_axioms'], (short, 'unexpected assumptions')
    assert receipt['independent_kernel_replay'][module] is True, (short, 'replay')
    assert receipt['normal_lake_target_passed'][module] is True, (short, 'normal Lake')
    stages = {stage['stage']: stage for stage in receipt['stages']}
    for gate in ['compile-', 'axioms-', 'replay-', 'normal-lake-target-']:
        assert stages[gate + module]['exit_code'] == 0, (short, gate)
    log = directory / ('compile-' + module + '.log')
    warnings = log.read_text().count('warning:')
    job = json.loads((directory / 'job.json').read_text())
    raw_job = job['content'][0]['text']
    try:
        metadata = json.loads(raw_job)
    except json.JSONDecodeError:
        metadata = json.loads(raw_job.replace('\\n', '\n'))
    assert metadata['status'] == 'succeeded' and metadata['exit_code'] == 0, (short, metadata)
    info = {'source_sha256': digest(source), 'object_sha256': item['object_sha256'],
            'receipt': str((directory / 'receipt.json').relative_to(ROOT)),
            'receipt_sha256': digest(directory / 'receipt.json'),
            'public_theorems': sum(kind == 'theorem' for kind, _ in declarations),
            'public_definitions': sum(kind == 'def' for kind, _ in declarations),
            'public_declarations': sorted(expected), 'compile_warnings': warnings,
            'axioms': {name: receipt['axioms'][name] for name in sorted(expected)},
            'job': job, 'job_metadata': metadata,
            'checker_scope': receipt['checker_scope'],
            'accepted_branch_head': receipt['accepted_branch_head'],
            'worktree_git_head': receipt['worktree_git_head'],
            'compiled_dependencies': receipt.get('compiled_dependencies', [])}
    report['final_modules'][module] = info
    report['total_public_declarations'] += len(expected)

manuscript = ROOT / 'frozen/analytic-appendix.tex'
data = manuscript.read_bytes()
blob = hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
assert blob == '7cf3bbb16cd8924565eb439e474e0674f04631da'
report['manuscript'] = {'repository': 'UyNewNas/chen-imbalanced-semiprimes',
                        'commit': 'b09e5791235ea2249ebc100db9d728251b276efa',
                        'path': 'paper/release-20261106/en/analytic-appendix.tex',
                        'git_blob': blob, 'sha256': digest(manuscript)}
# Bind local source snapshots, commands, target receipts, and the exact
# initial/final accepted environments without reclassifying historical hashes.
receipts_by_remote = {}
for receipt_path in sorted(EVIDENCE.glob('*/receipt.json')):
    value = json.loads(receipt_path.read_text())
    if 'evidence_dir' in value:
        receipts_by_remote[value['evidence_dir'] + '/receipt.json'] = receipt_path
for short, attempt in FINAL.items():
    directory = EVIDENCE / attempt
    receipt = json.loads((directory / 'receipt.json').read_text())
    assert digest(directory / 'input_config.json') == receipt['input_config_sha256']
    assert digest(directory / 'verifier.py') == receipt['verifier_sha256']
    accepted = receipts_by_remote[receipt['accepted_environment_receipt']]
    assert digest(accepted) == receipt['accepted_environment_receipt_sha256']
    assert json.loads(accepted.read_text())['status'] == 'ACCEPTED_ENVIRONMENT_REUSABLE'
    assert receipt['accepted_branch_head'] == '79cc679b7a85c817714dabb58c7280d1a5089163'
    assert receipt['worktree_git_head'] == '94790d4bedaccb85871c25a774d13d35d1a30a1f'
    assert receipt['mathlib_revision'] == 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'
    assert receipt['goldbach_revision'] == '09b97db5764ade1246bfb77206baa1b124760958'
    assert receipt['lean_toolchain'] == 'leanprover/lean4:v4.33.0-rc1'
    assert receipt['accepted_sources_unchanged_before'] == receipt['accepted_sources_unchanged_after']
    for dependency in receipt.get('compiled_dependencies', []):
        bound = receipts_by_remote[dependency['accepted_receipt']]
        assert digest(bound) == dependency['accepted_receipt_sha256']
        data = json.loads(bound.read_text())
        assert data['status'] == 'COMPILED_DEPENDENCY_AUDITED_REPLAYED'
        info = data['sources'][dependency['module']]
        assert info['source_sha256'] == dependency['source_sha256']
        assert info['object_sha256'] == dependency['object_sha256']
    declarations = receipt['sources']['ImbalancedChen.' + short]['audit_declarations']
    raw_axioms = (directory / ('axioms-ImbalancedChen.' + short + '.log')).read_text()
    parsed = {name: sorted(a.strip() for a in axioms.split(',') if a.strip())
              for name, axioms in re.findall(
                  r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                  raw_axioms, re.S)}
    assert set(parsed) == set(declarations), (short, 'raw public axiom coverage')
    for declaration in declarations:
        assert parsed[declaration] == sorted(receipt['axioms'][declaration])
counts = json.loads((EVIDENCE / 'environment_check_counts.json').read_text())
assert counts['source_module_and_path_count'] == 204
assert counts['primary_object_module_and_path_count'] == 101
assert counts['new_kernel_replays_in_environment_check'] == 0
report['environment_hash_check_classification'] = counts
assert len(report['final_modules']) == 3 and report['total_public_declarations'] == 8
report['new_closed_manuscript_analytic_subitems'] = 1
report['new_closed_production_nodes'] = 0
report['status'] = 'ACCEPTED_EXACT_SOURCE_EVIDENCE_INTEGRITY' 
(EVIDENCE / 'root_receipt_integrity.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'receipts': len(report['all_receipts']),
                  'final_modules': len(report['final_modules']),
                  'public_declarations': report['total_public_declarations']}, ensure_ascii=False))
