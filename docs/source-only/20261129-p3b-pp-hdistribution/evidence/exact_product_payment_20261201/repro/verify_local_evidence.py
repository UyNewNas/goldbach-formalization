"""Check the imported receipts against unchanged local sources and raw logs."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
rows = []
seen = set()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


for path in sorted((root / 'evidence').glob('*/receipt.json')):
    receipt = json.loads(path.read_text())
    if receipt.get('status') != 'COMPILED_DEPENDENCY_AUDITED_REPLAYED':
        continue
    directory = path.parent
    job_envelope = json.loads((directory / 'job.json').read_text())
    job = json.loads(next(c['text'] for c in job_envelope['content'] if c['type'] == 'text'))
    assert job['status'] == 'succeeded' and job['exit_code'] == 0, directory
    assert receipt['exit_code'] == 0 and not receipt['unexpected_axioms'], directory
    if 'continuation_of' in receipt:
        link=receipt['continuation_of']
        assert sha(directory/'previous_receipt.json') == link['sha256'], directory
        prior=json.loads((directory/'previous_receipt.json').read_text())
        assert prior['sources'] == receipt['sources'], directory
        assert prior['independent_kernel_replay'] == receipt['independent_kernel_replay'], directory
    for stage in receipt['stages']:
        assert stage['exit_code'] == 0, stage
        assert sha(directory / Path(stage['log']).name) == stage['log_sha256'], stage
    for module, source in receipt['sources'].items():
        assert module not in seen, 'multiple accepted versions: ' + module
        seen.add(module)
        relative = Path(*module.split('.')).with_suffix('.lean')
        local = root / relative
        if not local.is_file():
            local = root / 'dependencies' / relative
        snapshot = directory / 'sources' / relative
        assert sha(local) == sha(snapshot) == source['source_sha256'], module
        assert not source['forbidden_source_tokens'], module
        text = local.read_text()
        namespace = re.search(r'^namespace\s+([A-Za-z0-9_.]+)', text, re.M).group(1)
        declarations = re.findall(
            r'^(?:noncomputable\s+)?(def|abbrev|theorem|lemma)\s+([A-Za-z0-9_.]+)', text, re.M)
        public = [namespace + '.' + name for kind, name in declarations]
        assert public == source['audit_declarations'], module
        for declaration in public:
            assert declaration in receipt['axioms'], declaration
            assert set(receipt['axioms'][declaration]) <= allowed, declaration
        assert receipt['independent_kernel_replay'][module], module
        assert receipt['normal_lake_target_passed'][module], module
        rows.append({
            'module': module, 'source_path': str(local), 'source_sha256': source['source_sha256'],
            'object_sha256': source['object_sha256'], 'public_declaration_count': len(public),
            'public_theorem_count': sum(kind in ('theorem', 'lemma') for kind, _ in declarations),
            'public_definition_count': sum(kind in ('def', 'abbrev') for kind, _ in declarations),
            'provenance': 'existing_production_reverified' if 'dependencies' in local.relative_to(root).parts else 'new_proof_module',
            'receipt_path': str(path), 'receipt_sha256': sha(path),
            'job_id': job['job_id'], 'job_exit_code': job['exit_code'],
            'all_stage_log_hashes_match': True, 'local_source_snapshot_hash_matches': True,
            'compiled': True, 'named_axioms_audited': True, 'unexpected_axioms': [],
            'target_kernel_replay': True, 'normal_lake_target_passed': True,
            'checker_scope': receipt['checker_scope'],
            'continuation_of': receipt.get('continuation_of'),
            'accepted_branch_head': receipt['accepted_branch_head'],
            'worktree_git_head': receipt['worktree_git_head'],
            'lean_toolchain': receipt['lean_toolchain'],
            'mathlib_revision': receipt['mathlib_revision'],
            'goldbach_revision': receipt['goldbach_revision'],
        })
report = {'status': 'LOCAL_EVIDENCE_INTEGRITY_VERIFIED', 'accepted_module_count': len(rows),
          'public_declaration_count': sum(r['public_declaration_count'] for r in rows),
          'public_theorem_count': sum(r['public_theorem_count'] for r in rows),
          'public_definition_count': sum(r['public_definition_count'] for r in rows),
          'modules': rows}
for provenance in ('new_proof_module', 'existing_production_reverified'):
    subset = [r for r in rows if r['provenance'] == provenance]
    report[provenance] = {
        'module_count': len(subset),
        'public_theorem_count': sum(r['public_theorem_count'] for r in subset),
        'public_definition_count': sum(r['public_definition_count'] for r in subset),
    }
output = root / 'evidence' / 'local_evidence_integrity.json'
output.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'accepted_module_count': len(rows),
                  'public_declaration_count': report['public_declaration_count'],
                  'path': str(output)}))
