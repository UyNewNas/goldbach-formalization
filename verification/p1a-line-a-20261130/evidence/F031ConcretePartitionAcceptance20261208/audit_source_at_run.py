#!/usr/bin/env python3
"""Audit the fixed chunked F031 source without Lean or the generator.

The existing single-file audit is read, never changed. Only this audit's new
JSON report is written. This checks source identity and proof organization;
compiler, kernel, axiom and natural-row permutation verdicts are separate.
"""
from pathlib import Path
import gzip
import hashlib
import io
import json
import re
import subprocess
import tarfile


ROOT = Path('/workspace/scratch/523c12d0c02e')
REPO = ROOT / 'line-a'
SOURCE_COMMIT = '0342e015d83ae2f2afbec67770dc90fa1a4e64d3'
ARCHIVE_PATH = ('verification/p1a-line-a-20261130/evidence/'
                'F031Primitive2DCandidate20261206/'
                'F031-primitive-2d-candidate-and-pilot.tar.gz')
ARCHIVE_SHA = '326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989'
TRIAL_SHA = '32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf'
TREE_SHA = '4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31'
EXPECTED_SOURCE_SHA = 'f3b4e883b54a153b7676271c83e6c6120671520460afe12a2bea7bd7eab62801'
PREVIOUS_CHUNKED_SHA = '67eff2a99974aa568e83f80fa8fcb7cbe920c297011940124b43aa43e99346fc'
ROOT_BOUNDS = (8053063680, 159383552000, 8053063680, 159383552000)
FIRST = (8053063680, 12716605440, 8053063680, 12716605440)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data, separators=(',', ':'), sort_keys=True).encode()


def normalize(bounds):
    x0, x1, y0, y1 = bounds
    return (max(x0, y0), x1, y0, min(y1, x1))


metadata_bytes = (ROOT / 'a_concrete_partition_chunked_metadata.json').read_bytes()
metadata = json.loads(metadata_bytes)
source = (ROOT / 'a_concrete_partition_chunked.lean').read_text()
generator = (ROOT / 'a_concrete_partition_chunked_generate.py').read_bytes()
old_report_path = ROOT / 'a_concrete_source_audit.json'
old_report_hash = sha(old_report_path.read_bytes())
assert sha(source.encode()) == metadata['source_artifact']['sha256'] == EXPECTED_SOURCE_SHA
assert sha(generator) == metadata['generator_sha256']
assert metadata['source_commit'] == SOURCE_COMMIT
assert metadata['source_archive'] == ARCHIVE_PATH
assert metadata['source_archive_sha256'] == ARCHIVE_SHA
assert metadata['original_trial2_sha256'] == TRIAL_SHA
assert metadata['tree_sha256'] == TREE_SHA
assert metadata['coordinate_denominator'] == 805306368000
old_chunked_report = (ROOT / 'a_concrete_chunked_source_audit_attempt3.json').read_bytes()
assert json.loads(old_chunked_report)['sha256']['chunked_lean_source'] == PREVIOUS_CHUNKED_SHA
new_helper_line = '  rw [hj, hl, hr]\n  decide\n'
old_helper_line = '  rw [hj, hl, hr]\n'
assert source.count(new_helper_line) == 1
assert sha(source.replace(new_helper_line, old_helper_line, 1).encode()) == PREVIOUS_CHUNKED_SHA

archive_bytes = subprocess.check_output(
    ['git', 'show', SOURCE_COMMIT + ':' + ARCHIVE_PATH], cwd=REPO)
assert sha(archive_bytes) == ARCHIVE_SHA
with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode='r:gz') as archive:
    members = [m for m in archive.getmembers()
               if m.isfile() and Path(m.name).name == 'trial2.json']
    assert len(members) == 1
    trial_bytes = archive.extractfile(members[0]).read()
assert sha(trial_bytes) == TRIAL_SHA
original_rows = json.loads(trial_bytes)['leaves']
assert tuple(original_rows[0][:4]) == FIRST
tree_bytes = (REPO / 'verification/p1a-line-a-20261130/evidence/'
              'F031ResidualPartition20261208/closed-cut-tree.json.gz').read_bytes()
assert sha(tree_bytes) == TREE_SHA
witness = json.loads(gzip.decompress(tree_bytes))
assert witness['root'] == 11306 and witness['coordinate_denominator'] == 805306368000
nodes = witness['nodes']

# Independently derive the original DFS and node bounds. Carry raw path
# halfspaces throughout; normalize only for comparison at a node/terminal.
source_ids, spans, normalized_bounds, visited = [], {}, {}, set()
max_depth = 0


def walk_original(ref, bounds, depth):
    global max_depth
    max_depth = max(max_depth, depth)
    if ref < 0:
        row_id = -ref - 1
        assert normalize(bounds) == tuple(original_rows[row_id][:4])
        source_ids.append(row_id)
        return
    assert ref not in visited
    visited.add(ref)
    normalized_bounds[ref] = normalize(bounds)
    start = len(source_ids)
    axis, cut, left, right = nodes[ref]
    assert axis in (0, 1)
    x0, x1, y0, y1 = bounds
    left_bounds = ((x0, min(x1, cut), y0, y1) if axis == 0
                   else (x0, x1, y0, min(y1, cut)))
    right_bounds = ((max(x0, cut), x1, y0, y1) if axis == 0
                    else (x0, x1, max(y0, cut), y1))
    walk_original(left, left_bounds, depth + 1)
    walk_original(right, right_bounds, depth + 1)
    spans[ref] = (start, len(source_ids))


walk_original(11306, ROOT_BOUNDS, 0)
assert visited == set(range(11307))
assert len(source_ids) == len(set(source_ids)) == len(original_rows) == 11308
assert set(source_ids) == set(range(11308))
assert source_ids == metadata['source_row_ids_dfs']
chunk_refs, top_refs = [], []


def find_frontier(ref):
    lo, hi = spans[ref]
    if hi - lo <= 256:
        chunk_refs.append(ref)
    else:
        top_refs.append(ref)
        find_frontier(nodes[ref][2])
        find_frontier(nodes[ref][3])


find_frontier(11306)
assert chunk_refs == metadata['chunk_refs_dfs']
assert sorted(top_refs) == metadata['top_refs_postorder']
assert len(chunk_refs) == 61 and len(top_refs) == 60

# Extract independent literal definitions. Top rows may only append the
# corresponding original left and right children in their original order.
definition_pattern = re.compile(
    r'(?ms)^def ((?:tree|bounds|rows|tailRows)_\d+) : ([^=\n]+) :=(.*?)(?=\n\n)')
matches = list(definition_pattern.finditer(source))
definitions = {m[1]: (m[2].strip(), m[3].strip()) for m in matches}
assert len(definitions) == len(matches) == 364
all_refs = set(chunk_refs + top_refs)
assert {int(n.split('_')[1]) for n in definitions if n.startswith('tree_')} == all_refs
quad_pattern = r'⟨\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*⟩'


def parse_quad(text):
    match = re.fullmatch(quad_pattern, text)
    assert match
    return tuple(map(int, match.groups()))


def parse_row_literal(text):
    assert text.startswith('[') and text.endswith(']')
    body = text[1:-1]
    result = [tuple(map(int, row)) for row in re.findall(quad_pattern, body)]
    assert not re.sub(r'[\s,]', '', re.sub(quad_pattern, '', body))
    return result


row_lists, tree_tokens, literal_nodes, literal_leaf_ids = {}, {}, set(), []
for ref in chunk_refs:
    kind, body = definitions[f'tree_{ref}']
    assert kind == 'ClosedCutTree'
    tokens = re.findall(r'\.split|\.leaf|[()]|-?\d+', body)
    assert ''.join(tokens) == re.sub(r'\s+', '', body)
    position, chunk_ids = [0], []

    def parse_chunk(expected):
        p = position[0]
        if expected < 0:
            assert tokens[p] == '.leaf'
            position[0] += 1
            chunk_ids.append(-expected - 1)
            return
        assert expected not in literal_nodes
        literal_nodes.add(expected)
        assert tokens[p:p + 2] == ['(', '.split']
        axis, cut, left, right = nodes[expected]
        assert int(tokens[p + 2]) == axis and int(tokens[p + 3]) == cut
        position[0] += 4
        parse_chunk(left)
        parse_chunk(right)
        assert tokens[position[0]] == ')'
        position[0] += 1

    parse_chunk(ref)
    assert position[0] == len(tokens)
    lo, hi = spans[ref]
    assert chunk_ids == source_ids[lo:hi]
    literal_leaf_ids.extend(chunk_ids)
    tree_tokens[ref] = tokens
    kind, body = definitions[f'rows_{ref}']
    assert kind == 'List Bounds'
    if ref == chunk_refs[0]:
        assert ref == 229 and body == 'firstBounds :: tailRows_229'
        assert definitions['tailRows_229'][0] == 'List Bounds'
        actual_rows = [FIRST] + parse_row_literal(definitions['tailRows_229'][1])
    else:
        actual_rows = parse_row_literal(body)
    assert actual_rows == [tuple(original_rows[i][:4]) for i in chunk_ids]
    assert len(actual_rows) <= 256
    row_lists[ref] = actual_rows

for ref in sorted(top_refs):
    axis, cut, left, right = nodes[ref]
    kind, body = definitions[f'tree_{ref}']
    assert kind == 'ClosedCutTree'
    assert re.sub(r'\s+', ' ', body) == f'.split {axis} {cut} tree_{left} tree_{right}'
    kind, body = definitions[f'rows_{ref}']
    assert kind == 'List Bounds'
    assert re.sub(r'\s+', ' ', body) == f'rows_{left} ++ rows_{right}'
    row_lists[ref] = row_lists[left] + row_lists[right]
    tree_tokens[ref] = (['(', '.split', str(axis), str(cut)]
                        + tree_tokens[left] + tree_tokens[right] + [')'])
for ref in all_refs:
    kind, body = definitions[f'bounds_{ref}']
    assert kind == 'Bounds'
    assert parse_quad(body) == normalized_bounds[ref]

assert literal_nodes.isdisjoint(top_refs)
assert literal_nodes | set(top_refs) == set(range(11307))
assert literal_leaf_ids == source_ids
assert row_lists[11306] == [tuple(original_rows[i][:4]) for i in source_ids]
assert sha(canonical(source_ids)) == metadata['source_row_ids_dfs_sha256']
assert sha(canonical(row_lists[11306])) == metadata['source_rows_xy_dfs_sha256']
assert sha(canonical([row[:4] for row in original_rows])) == metadata['source_rows_xy_original_order_sha256']

# The prior single-file candidate was not accepted by Lean. Comparing its
# literal tree here checks organization identity only, not compiler success.
old_source = (ROOT / 'a_concrete_partition.lean').read_text()
old_line = old_source.split('def fixedTree : ClosedCutTree :=\n', 1)[1].split('\n', 1)[0]
assert tree_tokens[11306] == re.findall(r'\.split|\.leaf|[()]|-?\d+', old_line)
assert 'def fixedTree : ClosedCutTree := tree_11306' in source
assert 'def fixedRows : List Bounds := rows_11306' in source
assert 'def fixedTailRows : List Bounds := fixedRows.tail' in source
assert sha(old_report_path.read_bytes()) == old_report_hash

report = {
    'status': 'SOURCE_BINDING_AUDIT_ONLY',
    'verdict': 'PASS',
    'scope': 'F031 fixed geometry; chunk proof organization only',
    'source_commit': SOURCE_COMMIT,
    'source_archive': ARCHIVE_PATH,
    'sha256': {
        'original_archive': sha(archive_bytes),
        'original_trial2': sha(trial_bytes),
        'fixed_closed_cut_tree': sha(tree_bytes),
        'chunked_lean_source': sha(source.encode()),
        'chunked_generator': sha(generator),
        'chunked_metadata': sha(metadata_bytes),
        'previous_single_file_source': sha(old_source.encode()),
        'previous_single_file_audit_unchanged': old_report_hash,
        'previous_chunked_attempt3_report': sha(old_chunked_report),
        'audit_script': sha(Path(__file__).read_bytes()),
    },
    'statistics': {
        'chunks': len(chunk_refs),
        'top_splits': len(top_refs),
        'chunk_literal_splits': len(literal_nodes),
        'full_splits': len(visited),
        'full_leaves': len(source_ids),
        'max_tree_depth': max_depth,
        'min_chunk_leaves': min(len(row_lists[x]) for x in chunk_refs),
        'max_chunk_leaves': max(len(row_lists[x]) for x in chunk_refs),
        'declared_bounds_checked': len(all_refs),
        'first_chunk_ref': chunk_refs[0],
        'first_source_row_id': source_ids[0],
        'tail_row_count': len(row_lists[11306]) - 1,
    },
    'source_row_ids_dfs_sha256': sha(canonical(source_ids)),
    'source_rows_xy_dfs_sha256': sha(canonical(row_lists[11306])),
    'checks': {
        'each_original_tree_node_reached_once': True,
        'each_original_source_row_reached_once': True,
        'chunk_frontier_matches_original_complete_subtrees': True,
        'each_chunk_tree_literal_matches_original_subtree': True,
        'all_chunk_rows_are_original_trial_xy_literals': True,
        'all_top_tree_children_match_original_nodes': True,
        'all_top_append_children_preserve_original_left_right_order': True,
        'all_declared_bounds_equal_independently_normalized_original_path_bounds': True,
        'expanded_full_tree_equals_previous_single_file_literal_token_for_token': True,
        'flattened_dfs_rows_equal_original_trial_coordinates': True,
        'first_row0_retained_as_firstBounds_cons': True,
        'fixedTailRows_drops_only_first_row': True,
        'partition_and_dfs_order_unchanged': True,
        'previous_single_file_audit_unchanged': True,
        'only_change_from_previous_chunked_source_is_closed_boolean_decide_finish': True,
    },
    'independent_steps': [
        'Read and hash the immutable git archive, unique trial2 member, and fixed gzip tree witness.',
        'Traverse original nodes while retaining raw halfspaces; normalize only for node/leaf comparison.',
        'Derive the <=256-leaf complete-subtree frontier independently from original subtree leaf counts.',
        'Parse each chunk Lean tree literal and independent rows literal; compare every constructor, coordinate and source-row ID.',
        'Parse every top tree reference and append expression; check the original child IDs and left/right order.',
        'Expand all source references; compare the full tree tokens against the single-file literal and all DFS rows against trial2.',
    ],
    'manual_source_review': {
        'join_paths': 'congrArg2 List.append transports the two literal child bounds and already proved child lists',
        'join_xy': 'rw [hj, hl, hr] substitutes the three existing Boolean equalities; ordinary decide closes only (true && (true && true)) = true',
        'join_length': 'rewrites List.length_append and the two existing child length equalities',
        'terminal_declarations': [
            'fixed_closedLeaves',
            'originalCompactThird_eq_fixed_dfs_integrals',
            'leaf0Remainder_eq_fixed_dfs_tail',
            'originalCompactThird_le_leaf0_add_fixed_dfs_tail',
        ],
        'terminal_source_signatures_have_no_unfilled_hypotheses': True,
        'fixedTailRows_definition': 'fixedRows.tail, where fixedRows is an append of independent original coordinate literals',
        'tail_terms': 'actual integrals of original compactKernel over original leafRegion',
        'only_q80_upper_bound': 'previously accepted leaf0 numerator 16125661723914382, denominator 2^80',
    },
    'boundaries': {
        'lean_compile_run_by_this_audit': False,
        'kernel_run_by_this_audit': False,
        'lean_natural_row_order_permutation_proved': False,
        'source_id_uniqueness_is_python_audit_only': True,
        'proof_organization_only_no_new_partition': True,
        'new_numeric_coverage': 0,
        'F031': 'OPEN',
        'F037': 'OPEN',
    },
}
output = ROOT / 'a_concrete_chunked_source_audit.json'
output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'verdict': report['verdict'],
                  'statistics': report['statistics'], 'report': str(output),
                  'source_sha256': sha(source.encode())}, indent=2))
