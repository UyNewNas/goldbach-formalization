#!/usr/bin/env python3
"""Export the ORIGINAL F031 certificate in the accepted fixed DFS order.

This reuses the frozen full numerical replay and frozen cap witnesses.
It does not construct a sieve/primitive table, evaluate new integral charges,
run Lean, alter the partition, or promote Python checks to Lean proofs.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter, defaultdict
from fractions import Fraction as F
import gzip
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tarfile
import time
from types import SimpleNamespace

sys.dont_write_bytecode = True
SCRIPT = Path(__file__).resolve()
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', type=Path, help='Repository path; default: discover Git root from the script directory.')
parser.add_argument('--output', type=Path, help='Output directory; default: the script directory.')
args = parser.parse_args()
OUT = (args.output or SCRIPT.parent).resolve()
REPO = args.repo.resolve() if args.repo is not None else Path(subprocess.check_output(
    ['git', '-C', str(SCRIPT.parent), 'rev-parse', '--show-toplevel'], text=True).strip()).resolve()
COMMAND = shlex.join(['python3', *sys.argv])
BASELINE = 'd0d4ac8af1244716b078fac1776f8f7dc5c00cba'
ARCHIVE_COMMIT = '0342e015d83ae2f2afbec67770dc90fa1a4e64d3'
E = 'verification/p1a-line-a-20261130/evidence/'
Q, DEN = 2**80, 805306368000
THETA, MU, RHO, DELTA = F(299, 500), F(25, 128), F(19, 96), F(1, 100)
ACCEPTED_IDS = [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11, 17, 13, 53, 14, 54, 15]
ACCEPTED_PREFIX_Q80 = 2725804391339037374
COMPACT_BOUND = F(11960259849166, 10**14)
START = time.monotonic()
INPUTS = OUT / 'inputs'
INPUTS.mkdir(parents=True, exist_ok=True)
pins = {}


def sha(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def json_bytes(value, pretty=False):
    if pretty:
        return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()
    return (json.dumps(value, separators=(',', ':'), ensure_ascii=False) + '\n').encode()


def record_input(key, raw, origin, expected=None, save=True):
    digest = sha(raw)
    if expected is not None:
        assert digest == expected, (key, digest, expected)
    pins[key] = dict(bytes=len(raw), sha256=digest, origin=origin)
    if save:
        (INPUTS / key).write_bytes(raw)
    return raw


def read_git(path, ref=BASELINE):
    return subprocess.check_output(['git', 'show', f'{ref}:{path}'], cwd=REPO)


def git_input(key, path, expected=None, ref=BASELINE):
    return record_input(key, read_git(path, ref), dict(git_commit=ref, path=path), expected)


archive_path = E + 'F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz'
archive = record_input(
    'ORIGINAL_CANDIDATE_ARCHIVE', read_git(archive_path, ARCHIVE_COMMIT),
    dict(git_commit=ARCHIVE_COMMIT, path=archive_path),
    '326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989', False)
with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as tar:
    archive_manifest = json.loads(tar.extractfile('MANIFEST.json').read())
    for name in ['trial2.json', 'certify_compact_2d.py', 'validate_2d.py',
                 'continue_trial.py', 'REPLAY.json']:
        expected = archive_manifest['members'][name]
        raw = tar.extractfile(name).read()
        assert len(raw) == expected['bytes']
        record_input(name, raw, dict(archive='ORIGINAL_CANDIDATE_ARCHIVE', member=name),
                     expected['sha256'])
trial = json.loads((INPUTS / 'trial2.json').read_bytes())
replay = json.loads((INPUTS / 'REPLAY.json').read_bytes())
producer_sha = 'fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c'
trial_sha = '32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf'
assert pins['certify_compact_2d.py']['sha256'] == producer_sha
assert pins['trial2.json']['sha256'] == trial_sha
assert trial['source_sha256'] == replay['source_sha256'] == producer_sha
assert replay['candidate_sha256'] == trial_sha
assert replay['status'] == 'RATIONAL_REPLAY_AND_GEOMETRY_CHECK_PASS_NOT_LEAN_CERTIFICATE'
assert replay['leaves_replayed'] == trial['leaf_boxes'] == len(trial['leaves']) == 11308
assert replay['inner_pieces_replayed'] == trial['inner_piece_count_final'] == 91193
assert replay['complete_outer_partition'] and trial['partition_complete']
assert replay['upper_numerator'] == trial['upper_numerator']
assert int(trial['upper_denominator']) == int(replay['upper_denominator']) == Q
assert replay['original_sieve_table_sha256'] == '245dee4456df8eb7661ddba899473e251ad73aab9d22bd0d8bebdf2cc7af5fdb'

cap_dir = E + 'F031CapGeometry20261207/'
cap_publication = json.loads(git_input('CAP_PUBLICATION.json', cap_dir + 'CAP_PUBLICATION.json'))
cap_parts = []
for part in cap_publication['archive']['parts']:
    raw = read_git(cap_dir + part['name'])
    assert len(raw) == part['bytes'] and sha(raw) == part['sha256']
    pins['cap/' + part['name']] = dict(bytes=len(raw), sha256=sha(raw),
                                      origin=dict(git_commit=BASELINE, path=cap_dir + part['name']))
    cap_parts.append(raw)
cap_archive = b''.join(cap_parts)
assert len(cap_archive) == cap_publication['archive']['bytes']
record_input('CAP_ARCHIVE', cap_archive,
             dict(parts=[p['name'] for p in cap_publication['archive']['parts']]),
             '3cee89f7b6bab468a2af4a49923639d909d090efe90927a7c52b7272b23d4143', False)
with tarfile.open(fileobj=io.BytesIO(cap_archive), mode='r:gz') as tar:
    cap_bytes = tar.extractfile('CAP_WITNESSES.json.gz').read()
record_input('CAP_WITNESSES.json.gz', cap_bytes,
             dict(archive='CAP_ARCHIVE', member='CAP_WITNESSES.json.gz'),
             '04bb5af2ef2f8e6a3877f43a913f746f4a03f4fc7d1c5a1e057efad2f7f4a93e')
cap = json.loads(gzip.decompress(cap_bytes))
assert cap['source_sha256'] == producer_sha and cap['trial2_sha256'] == trial_sha
assert cap['leaf_count'] == 11308 and cap['split_pieces'] == len(cap['rows']) == 91193
assert cap['empty_leaves'] == 0
extractor = git_input('extract_cap_witnesses.py', cap_dir + 'extract_cap_witnesses.py',
                     '3145577504a82105647eff1d883623476c537f8f8d456416e35bf871eed4836e')
cap_code = git_input('P2OriginalCompactPrimitive2DCap.lean', cap_dir + 'P2OriginalCompactPrimitive2DCap.lean',
                    '25a187fe9959157f342da19fa8f9550fe18c45918e720886e6fc4ed6ea5235ea')

source_map = json.loads(git_input(
    'SOURCE_MAP.json', E + 'F031ConcretePartitionAcceptance20261208/SOURCE_MAP.json',
    'a3e0840b052055a7514cb3f6b959f8e21976f00f389069114145e5c1dcb1335d'))
tree = json.loads(gzip.decompress(git_input(
    'closed-cut-tree.json.gz', E + 'F031ResidualPartition20261208/closed-cut-tree.json.gz',
    '4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31')))
assert tree['root'] == source_map['tree_root'] == 11306
assert tree['coordinate_denominator'] == source_map['coordinate_denominator'] == DEN
assert tree['trial2_sha256'] == source_map['original_trial2_sha256'] == trial_sha
git_input('P4AOriginalCompactConcretePartition.lean',
          E + 'F031ConcretePartitionAcceptance20261208/P4AOriginalCompactConcretePartition.lean',
          'f3b4e883b54a153b7676271c83e6c6120671520460afe12a2bea7bd7eab62801')
integer_code = git_input('P4AOriginalCompactIntegerPartition.lean',
                        E + 'F031ConcretePartitionAcceptance20261208/P4AOriginalCompactIntegerPartition.lean')
assert b'(b.y1 : \xe2\x84\x9a) / 805306368000, 0, 0' in integer_code
git_input('P2OriginalCompactPrimitive2DLeaf.lean',
          E + 'F031LeafAggregation20261207/P2OriginalCompactPrimitive2DLeaf.lean',
          'd6a444fbd3619b2f303a169e53b804749889694e664ce344666cd6ce7faa9d62')
git_input('P2OriginalCompactPrimitive2DLogMoments.lean',
          E + 'F031HistoricLogMoments20261207/P2OriginalCompactPrimitive2DLogMoments.lean')
prefix_src = git_input('P4AOriginalCompactPrefix18Split.lean',
                      E + 'F031Prefix18D9ReuseAcceptance20261209/P4AOriginalCompactPrefix18Split.lean')
assert b'originalCompactThirdCorrection \xe2\x89\xa4 q80 2725804391339037374 +' in prefix_src
prefix_validation = json.loads(git_input('PREFIX18_VALIDATION.json',
                                         E + 'F031Prefix18D9ReuseAcceptance20261209/VALIDATION.json'))
assert prefix_validation['scope']['covered_trial2_row_ids'] == ACCEPTED_IDS
assert prefix_validation['scope']['remaining_dfs_integrals'] == 11290

# Reuse the exact historical log algorithm for the consumed finite guards.
# Importing these modules does not create a SieveTable or Primitive object.
for name, digest in [
    ('certify_extended_prefix.py', '1b77aa5deb90e0f39e06c776847a7e9fff27e23d584036955741b015ca05ad29'),
    ('certify_conservative_chen.py', '67b9429667e18786058e0fe58676fbe09d556868468f1281166cac2b55f8604e')]:
    git_input(name, E + 'F031OriginalForestCandidate/' + name, digest)
sys.path.insert(0, str(INPUTS))
import certify_extended_prefix as orig
assert orig.Q == Q and orig.DEN == DEN
assert (orig.THETA, orig.MU, orig.RHO, orig.TAIL_CUTOFF) == (THETA, MU, RHO, DELTA)

# The existing exact cap extractor's finite rational predicates are reused
# verbatim; no optimization or new cap choice is performed.
selected = [node for node in ast.parse(extractor).body
            if isinstance(node, ast.FunctionDef) and node.name in {'upper', 'diff', 'gates'}]
assert len(selected) == 3
cap_env = {'F': F, 'm': SimpleNamespace(mu=MU)}
exec(compile(ast.Module(body=selected, type_ignores=[]), '<pinned cap finite predicates>', 'exec'), cap_env)
upper, gates = cap_env['upper'], cap_env['gates']
branch_bits = dict(zip(['x', 'y', 'xy', 'xz', 'yz', 'xyz'],
                      [(1, 0, 0), (0, 1, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]))

ids, tree_leaves, nodes_seen, block_ranges = [], {}, set(), {}


def walk(ref, raw, normalized, path):
    start = len(ids)
    if ref < 0:
        sid = -ref - 1
        assert sid not in tree_leaves
        assert normalized == trial['leaves'][sid][:4]
        ids.append(sid)
        tree_leaves[sid] = dict(raw_path_bounds=raw, normalized_bounds=normalized,
                                tree_path_refs=path + [ref])
    else:
        assert ref not in nodes_seen
        nodes_seen.add(ref)
        axis, cut, left, right = tree['nodes'][ref]
        assert axis in (0, 1)
        for child, low in [(left, True), (right, False)]:
            rb, nb = raw[:], normalized[:]
            j = 2 * axis + (1 if low else 0)
            op = min if low else max
            rb[j], nb[j] = op(rb[j], cut), op(nb[j], cut)
            nb = [max(nb[0], nb[2]), nb[1], nb[2], min(nb[3], nb[1])]
            walk(child, rb, nb, path + [ref])
    block_ranges[ref] = [start, len(ids)]


root_bounds = [8053063680, 159383552000, 8053063680, 159383552000]
walk(tree['root'], root_bounds[:], root_bounds[:], [])
assert len(ids) == len(set(ids)) == 11308 and sorted(ids) == list(range(11308))
assert len(nodes_seen) == len(tree['nodes']) == 11307
assert ids == source_map['source_row_ids_dfs'] and ids[:18] == ACCEPTED_IDS
assert block_ranges[443] == [260, 447]
chunk443 = next(item for item in source_map['chunk_details'] if item['ref'] == 443)
assert ids[260:447] == chunk443['source_row_ids_dfs'] and chunk443['leaves'] == 187
assert not (set(ids[18:]) & set(ACCEPTED_IDS))

cap_by_leaf = defaultdict(list)
cap_keys = set()
for index, part in enumerate(cap['rows']):
    key = (part['leaf'], part['piece'], part['subpiece'])
    assert key not in cap_keys
    cap_keys.add(key)
    cap_by_leaf[part['leaf']].append((index, part))
assert set(cap_by_leaf) == set(range(11308))
assert all(len(cap_by_leaf[sid]) == trial['leaves'][sid][5] for sid in range(11308))
assert Counter(p['witness'] for p in cap['rows']) == Counter(cap['witness_counts'])

records = []
counts = Counter()
for dfs, sid in enumerate(ids[18:], 18):
    coords = trial['leaves'][sid][:4]
    x0, x1, y0, y1 = tuple(F(x, DEN) for x in coords)
    diag = x0 == y0 and x1 == y1
    assert DELTA <= x0 < x1 <= RHO and DELTA <= y0 < y1 <= RHO
    assert diag or y1 <= x0
    assert x1 <= MU or MU <= x0
    zmax = min(y1, (THETA - x0 - y0) / 3)
    zcore = min(y0, (THETA - x1 - y1) / 3, zmax)
    assert DELTA < zmax  # The frozen source contains no empty leaf.
    lx, hx = orig.logarithmic_width(coords[0], coords[1])
    ly, hy = orig.logarithmic_width(coords[2], coords[3])
    assert 0 < lx <= hx and 0 < ly <= hy
    previous_stop = DELTA
    zpieces = []
    for cap_index, part in cap_by_leaf[sid]:
        rect = tuple(map(F, part['rect']))
        plane = tuple(map(F, part['plane']))
        assert rect[:4] == (x0, x1, y0, y1)
        zlo, zhi = rect[4:]
        assert zlo == previous_stop and zlo < zhi <= zmax
        assert zhi <= zcore or zcore <= zlo
        assert part['core'] == (zhi <= zcore)
        label = part['witness']
        witness = label if label in ('above', 'base') else (label, branch_bits[label])
        assert plane[1] <= 1 and plane[2] <= 1 and upper(rect, plane) <= THETA
        assert gates(rect, plane, witness)
        assert not (diag and label == 'above') or plane[1] == plane[2]
        zpieces.append(dict(
            frozen_cap_row_index=cap_index,
            producer_piece_index=part['piece'], producer_subpiece_index=part['subpiece'],
            z_start=part['rect'][4], stop=part['rect'][5],
            plane=part['plane'], witness=label, core=part['core']))
        previous_stop = zhi
        counts['zpieces'] += 1
        counts['core' if part['core'] else 'fringe'] += 1
        counts['witness_' + label] += 1
    assert previous_stop == zmax
    assert len(zpieces) == trial['leaves'][sid][5]
    counts['diagonal' if diag else 'off_diagonal'] += 1
    records.append(dict(
        original_id=sid, dfs_index=dfs, remainder_index=dfs - 18,
        source_trial_row=trial['leaves'][sid],
        bounds_integer=coords, coordinate_denominator=DEN,
        lean_rect=[str(x) for x in (x0, x1, y0, y1, F(0), F(0))],
        z_cutoff=str(DELTA), zmax=str(zmax), zcore=str(zcore),
        diagonal=diag, physical_kernel_coefficient=4,
        outer_rounding_multiplier=2 if diag else 4,
        log_width_q80=dict(x=[str(lx), str(hx)], y=[str(ly), str(hy)]),
        original_box_charge_q80=trial['leaves'][sid][4],
        original_piece_count=trial['leaves'][sid][5],
        zpieces=zpieces, **tree_leaves[sid]))
    if (dfs - 17) % 2000 == 0:
        print(json.dumps(dict(stage='export_and_exact_geometry_checks', rows=dfs - 17,
                              elapsed_seconds=round(time.monotonic() - START, 3))), flush=True)

assert len(records) == 11290
assert [r['original_id'] for r in records] == ids[18:]
block = records[260 - 18:447 - 18]
assert len(block) == 187 and [r['original_id'] for r in block] == ids[260:447]
assert all(not r['diagonal'] for r in block)
prefix_original = sum(int(trial['leaves'][sid][4]) for sid in ACCEPTED_IDS)
remaining = sum(int(r['original_box_charge_q80']) for r in records)
block_sum = sum(int(r['original_box_charge_q80']) for r in block)
whole_original = sum(int(row[4]) for row in trial['leaves'])
mixed_whole = ACCEPTED_PREFIX_Q80 + remaining
assert prefix_original == 1637284467372814195
assert remaining == 144428569432343675334761
assert block_sum == 633014006619969263394
assert whole_original == int(trial['upper_numerator']) == prefix_original + remaining
assert mixed_whole == 144431295236735014372135
assert sum(r['original_piece_count'] for r in block) == 1162
assert F(mixed_whole, Q) < COMPACT_BOUND
assert F(whole_original, Q) < F(11947, 100000) < F(mixed_whole, Q)
gap = COMPACT_BOUND - F(mixed_whole, Q)
budget = dict(
    q80_denominator=str(Q), original_whole_q80=str(whole_original),
    original_prefix18_q80=str(prefix_original), accepted_prefix18_q80=str(ACCEPTED_PREFIX_Q80),
    accepted_minus_original_prefix18_q80=str(ACCEPTED_PREFIX_Q80 - prefix_original),
    original_remaining11290_q80=str(remaining), original_block443_187_q80=str(block_sum),
    mixed_whole_q80=str(mixed_whole), mixed_whole_exact=str(F(mixed_whole, Q)),
    frozen_F031_compact_bound_literal='11960259849166/100000000000000',
    frozen_F031_compact_bound_exact=str(COMPACT_BOUND),
    strict_gap_exact=str(gap),
    strict_cross_product_difference=str(11960259849166 * Q - mixed_whole * 10**14),
    strict_compact_comparison_pass=True,
    historical_original_trial_target='11947/100000',
    historical_original_trial_target_met=True,
    mixed_meets_original_producer_target=False,
    mixed_above_original_producer_target_exact=str(F(mixed_whole, Q) - F(11947, 100000)),
    mixed_meets_frozen_F031_compact_bound=True,
    prefix_substitution='Old prefix18 row charges are removed as a finite data sum; actual integral prefix18 uses the already accepted bound. No real upper bounds are subtracted.',
    G1_G4_and_F037='No gain, same-policy condition, independent error reserve, or F037 obligation is discharged by this F031 compact certificate.')

common = dict(
    schema='F031_ORIGINAL_FIXED_DFS_CERTIFICATE_V1',
    status='PYTHON_CERT_VERIFIED_WITH_REUSED_FROZEN_FULL_REPLAY_NOT_LEAN_NUMERIC_KERNEL_VERIFIED',
    goal='F031', phase='S1 b=3/4', baseline_commit=BASELINE,
    archive_commit=ARCHIVE_COMMIT, coordinate_denominator=DEN, q80_denominator=str(Q),
    original_integral_grid=16384, original_table_maximum=12,
    lean_rect_z_fields='0,0 exactly as IntegerPartition.toRect; original physical z endpoints remain in zpieces.',
    original_numeric_interpreter='certify_compact_2d.py::box(Primitive(16384), original cell)',
    lean_numeric_interpreter='ImbalancedChen.P2OriginalCompactPrimitive2DLeaf.boxCharge',
    lean_geometry_supplier='ImbalancedChen.P2OriginalCompactPrimitive2DLeaf.box_sound',
    numerical_replay_scope='Frozen REPLAY.json reused for all11308 rows; no point/primitive table or box charge recomputed this run.',
    current_checks='Exact source pins, immutable IDs/DFS/tree path bounds, archived cap identities, all consumed finite cap/chain/log guards, integer sums and strict scalar comparison.',
    source_trial2_sha256=trial_sha, source_producer_sha256=producer_sha,
    source_tree_sha256=pins['closed-cut-tree.json.gz']['sha256'],
    source_map_sha256=pins['SOURCE_MAP.json']['sha256'],
    source_cap_witnesses_sha256=pins['CAP_WITNESSES.json.gz']['sha256'],
    source_numeric_replay_sha256=pins['REPLAY.json']['sha256'],
    no_new_lean_numeric_coverage=True,
    lean_consumer='ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_original_certificate',
    concrete_lean_rows_instantiated=False,
    lean_premises_discharged=dict(hSource=False, hGeometry=False, hNumeric=False, hSum=False),
    canonical_source_identity='rows.map Row.rect = (fixedRows.drop 18).map toRect; exact complete six-field Rect equality, including z0=z1=0, in original DFS order.',
    originalRemainderUpper='144428569432343675334761',
    explicit_lean_obligations=[
        'hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect',
        'hGeometry : forall row in rows, GeometryOK row',
        'hNumeric : forall row in rows, NumericOK row (original boxCharge <= row.upper)',
        'hSum : (rows.map Row.upper).sum = originalRemainderUpper, where originalRemainderUpper = 144428569432343675334761'])

outputs = {}


def output(name, value, compressed=False):
    plain = json_bytes(value, pretty=not compressed)
    raw = gzip.compress(plain, mtime=0) if compressed else plain
    (OUT / name).write_bytes(raw)
    outputs[name] = dict(bytes=len(raw), sha256=sha(raw),
                         uncompressed_bytes=len(plain), uncompressed_sha256=sha(plain))


output('REMAINING11290.json.gz', dict(common, dfs_interval=[18, 11308],
    payload_role='Complete original remainder data for the declared consumer; concrete Lean rows are not instantiated.',
    leaf_count=11290, unique_original_ids=11290, counts=dict(counts),
    upper_sum_q80=str(remaining), rows=records), True)
output('BLOCK443_187.json.gz', dict(common, original_tree_ref=443, dfs_interval=[260, 447],
    payload_role='Exact ref443 data subset only; not a complete input to the full-remainder consumer or its hSource/hSum.',
    leaf_count=187, unique_original_ids=187, original_parent_bounds=chunk443['bounds'],
    zpiece_count=1162, upper_sum_q80=str(block_sum), rows=block), True)
output('EXACT_BUDGET.json', budget)
output('INPUT_PINS.json', pins)
manifest = dict(
    schema='F031_ORIGINAL_CERTIFICATE_EXPORT_MANIFEST_V1',
    status=common['status'], baseline_commit=BASELINE,
    concrete_lean_rows_instantiated=False,
    lean_premises_discharged=dict(hSource=False, hGeometry=False, hNumeric=False, hSum=False),
    script_sha256=sha(Path(__file__).read_bytes()),
    remaining_dfs_interval=[18, 11308], remaining_count=11290,
    remaining_original_ids_dfs=ids[18:], accepted_prefix_ids=ACCEPTED_IDS,
    block443_dfs_interval=[260, 447], block443_original_ids_dfs=ids[260:447],
    remaining_counts=dict(counts),
    block443_counts=dict(leaves=187, zpieces=1162, diagonal=0,
                        core=sum(p['core'] for r in block for p in r['zpieces']),
                        fringe=sum(not p['core'] for r in block for p in r['zpieces'])),
    sums=budget, outputs=outputs,
    current_execution=dict(command=COMMAND, repository=str(REPO), output=str(OUT),
                           repo_selection='argument' if args.repo is not None else 'git_autodiscovery',
                           elapsed_seconds=round(time.monotonic() - START, 6),
                           exit_status_recorded_by_parent_process=True,
                           all_assertions_reached=True,
                           current_point_table_constructions=0,
                           current_primitive_table_constructions=0,
                           current_box_charge_evaluations=0,
                           current_cap_subpieces_checked=counts['zpieces'],
                           current_leaf_geometry_checks=11290),
    historical_numeric_replay=dict(
        reused=True, rerun_in_current_export=False,
        receipt='inputs/REPLAY.json', verifier='inputs/validate_2d.py',
        producer='inputs/certify_compact_2d.py', data='inputs/trial2.json',
        rows=11308, inner_pieces=91193,
        table_sha256=replay['original_sieve_table_sha256'],
        original_reported_seconds=replay['replay_seconds'],
        original_exit_code='Not separately archived in REPLAY.json; not invented here.',
        analytic_assumptions=replay['analytic_assumptions']),
    no_missing_export_fields=True,
    lean_status=dict(new_numeric_kernel_verified_rows=0, actual_remaining=11290,
                     new_closed_frozen_formulas=0, F031='OPEN', F037='OPEN',
                     concrete_lean_rows_instantiated=False,
                     lean_premises_discharged=dict(hSource=False, hGeometry=False, hNumeric=False, hSum=False),
                     concrete_hSource_hGeometry_hNumeric_hSum='All four premises remain undischarged in Lean for these concrete data; no Python Boolean is a proof term.'),
    source_roles=common)
output('MANIFEST.json', manifest)
print(json.dumps(dict(status=manifest['status'],
                      remaining_count=11290, zpieces=counts['zpieces'],
                      remaining_q80=str(remaining), block443_q80=str(block_sum),
                      mixed_whole_q80=str(mixed_whole), strict_gap_exact=str(gap),
                      elapsed_seconds=round(time.monotonic() - START, 6),
                      outputs=outputs)), flush=True)
