"""Bind the preserved ID54 source review to the actual accepted objects."""
from pathlib import Path
import hashlib
import json

p = Path(__file__).resolve().parent
review = json.loads((p / 'SOURCE_AUDIT.json').read_text())
validation = json.loads((p / 'VALIDATION.json').read_text())
assert review['source_review_only'] is True
assert not review['semantic_blockers_found']
assert validation['status'] == 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW54_D10_REUSE_AND_PREFIX17_CONSUMERS'
assert validation['scope']['new_trial2_row_ids'] == [54]
assert validation['scope']['remaining_dfs_integrals'] == 11291
assert all(x['exit_code'] == 0 for x in validation['phases'])
assert len(validation['phases']) == 6
objects = {x['module'].split('.')[-1] + '.lean': x for x in validation['new_objects']}
bindings = []
for item in review['reviewed_sources']:
    obj = objects[item['file']]
    src = p / 'src' / ('ImbalancedChen' if item['file'].startswith(('P2', 'P4')) else '') / item['file']
    raw = src.read_bytes()
    assert len(raw) == item['bytes'] == obj['source_bytes']
    assert hashlib.sha256(raw).hexdigest() == item['sha256'] == obj['source_sha256']
    bindings.append({'source': item['file'], 'source_sha256': item['sha256'],
                     'object_sha256': obj['object_sha256'], 'object_bytes': obj['object_bytes']})
assert len(bindings) == 3
dag = validation['dag']
assert not dag['project_axioms'] and not dag['forbidden_reachable']
assert all(dag['required_reachable_from_final_bound'].values())
assert all(dag['required_reachable_from_new_numeric_root'].values())
assert not dag['old_actual_leaf_numeric_roots_in_new_numeric_closure']
assert validation['imports']['prior_round_pins_matched'] == 92
assert validation['imports']['count'] == 94
assert not validation['imports']['prior_round_pin_mismatches']
assert all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'}
           for v in validation['axioms'].values())
result = {
    'status': 'PASS_SOURCE_REVIEW_BOUND_TO_ACTUAL_STRICT_KERNEL_DAG_AXIOM_IMPORT_EVIDENCE',
    'source_review_preserved_without_status_rewrite': True,
    'source_review_sha256': hashlib.sha256((p / 'SOURCE_AUDIT.json').read_bytes()).hexdigest(),
    'validation_sha256': hashlib.sha256((p / 'VALIDATION.json').read_bytes()).hexdigest(),
    'screen_sha256': hashlib.sha256((p / 'ROW54_REUSE_SCREEN.json').read_bytes()).hexdigest(),
    'bindings': bindings, 'accepted_unique_new_source_ids': [54],
    'remaining_actual_integrals_before': 11292, 'remaining_actual_integrals_after': 11291,
    'source_parent_commit': validation['source_parent_commit'],
    'source_parent_commit_published': False,
    'F031': 'OPEN', 'F037': 'OPEN',
    'new_closed_frozen_formulas': 0, 'new_closed_s1_roots': 0,
    'complete_project_build_or_root_closure_claimed': False,
    'restoration_status': 'PENDING_SEPARATE_CHECKPOINT',
    'github_publish_status': 'BLOCKED_BY_AUTOMATIC_APPROVAL_REVIEW',
}
(p / 'SCOPE_VALIDATION_BINDING.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'scope_binding_status': result['status'], 'source_object_bindings': len(bindings)}))
