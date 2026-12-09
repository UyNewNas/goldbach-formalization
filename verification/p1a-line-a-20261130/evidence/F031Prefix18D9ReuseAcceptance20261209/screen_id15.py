#!/usr/bin/env python3
"""Exact source/geometry/reuse/cost screen for original ID15 after prefix17.

No Lean, remote task, point table, new source certificate or publication is run.
Only the pinned producer's pure Fraction geometry functions are replayed.
The only writes are this directory's ROW15_REUSE_SCREEN.json and notes.
"""
import ast
import copy
import gzip
import hashlib
import io
import json
import re
import subprocess
import tarfile
from fractions import Fraction as F
from pathlib import Path

REPO = Path('/workspace/scratch/26b31f583672/a-repo')
OUT = Path(__file__).resolve().parent
assert OUT == Path('/workspace/scratch/26b31f583672/id15-screen')
HEAD = 'c715653090fce5fc2d3caa6ef6f782e977aad35f'
ARCHIVE_COMMIT = '0342e015d83ae2f2afbec67770dc90fa1a4e64d3'
PREFIX = 'verification/p1a-line-a-20261130/evidence/'
PREV_REL = PREFIX + 'F031Prefix17D10ReuseAcceptance20261209/'
PREV = REPO / PREV_REL
sha = lambda b: hashlib.sha256(b).hexdigest()


def git_read(path, ref=HEAD):
    return subprocess.check_output(['git', 'show', ref + ':' + path], cwd=REPO)


def identity(path, data, **extra):
    return dict(path=str(path), bytes=len(data), sha256=sha(data), **extra)


def load_receipt(name):
    data = git_read(PREV_REL + name)
    assert (PREV / name).read_bytes() == data
    return json.loads(data), identity(PREV / name, data, git_commit=HEAD)


archive_path = PREFIX + 'F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz'
archive = git_read(archive_path, ARCHIVE_COMMIT)
assert sha(archive) == '326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989'
with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as tar:
    trial_bytes = tar.extractfile('trial2.json').read()
    producer = tar.extractfile('certify_compact_2d.py').read()
assert sha(trial_bytes) == '32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf'
assert sha(producer) == 'fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c'
trial = json.loads(trial_bytes)
row = trial['leaves'][15]
assert row == [45361397760, 64015564800, 26707230720, 36034314240, '56046305366463061', 2]
cached = json.loads(Path('/workspace/scratch/523c12d0c02e/f031_partition_work/trial2.json').read_text())
assert cached['leaves'][15] == row

# Do not execute the producer's imports, Primitive/SieveTable, box or main.
function_names = {'v', 'cap_affine', 'max_hull', 'pieces'}
source_ast = ast.parse(producer)
selected_ast = [n for n in source_ast.body if
    (isinstance(n, ast.FunctionDef) and n.name in function_names) or
    (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'BRANCHES' for t in n.targets))]
assert len(selected_ast) == 5
env = {'F': F, 'mu': F(25, 128)}
exec(compile(ast.Module(body=selected_ast, type_ignores=[]), '<pinned geometry only>', 'exec'), env)

Q = 2**80
DEN = 805306368000
theta, z0 = F(299, 500), F(1, 100)
x0, x1, y0, y1 = [F(n, DEN) for n in row[:4]]
zmax = min(y1, (theta-x0-y0)/3)
zcore = min(y0, (theta-x1-y1)/3, zmax)
assert [x0, x1, y0, y1, z0, zmax] == [F(721,12800), F(407,5120), F(849,25600), F(2291,51200), F(1,100), F(2291,51200)]
hull = list(env['pieces'](x0, x1, y0, y1, z0, zmax, False))
assert hull == [(z0, zmax, (F(153,256), F(0), F(0), F(-3,8)))]
pieces = []
for zl, zh, plane in hull:
    zs = [zl, zcore, zh] if zl < zcore < zh else [zl, zh]
    for lo, hi in zip(zs, zs[1:]):
        a, b, c, d = plane
        A0 = a+(b-1)*x1+(c-1)*y1
        C0 = d-1
        pieces.append({'z_lower': str(lo), 'z_upper': str(hi), 'core': hi <= zcore,
                       'plane_abcd': list(map(str, plane)), 'A0': str(A0), 'C0': str(C0),
                       'old_parameter_gate': str(A0/hi+C0), 'inverse_z_width': str(1/lo-1/hi)})
assert len(pieces) == row[5] == 2

tree_path = PREFIX + 'F031ResidualPartition20261208/closed-cut-tree.json.gz'
tree_bytes = git_read(tree_path)
assert sha(tree_bytes) == '4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31'
tree = json.loads(gzip.decompress(tree_bytes))


def dfs(ref, path):
    if ref < 0:
        yield -ref-1, path+[ref]
    else:
        _, _, left, right = tree['nodes'][ref]
        yield from dfs(left, path+[ref])
        yield from dfs(right, path+[ref])


walk = dfs(tree['root'], [])
# The next entry is read for identity only; no later row/geometry/charge is inspected.
first19 = [next(walk) for _ in range(19)]
assert first19[17][0] == 15 and first19[18][0] == 16
path = first19[17][1]
assert path == [11306, 11049, 229, 228, 20, 19, 15, -16]
raw = [8053063680, 159383552000, 8053063680, 159383552000]
normalized = raw[:]
steps = []
for node, nextref in zip(path, path[1:]):
    axis, cut, left, right = tree['nodes'][node]
    assert nextref in [left, right]
    branch = 'left' if nextref == left else 'right'
    index = 2*axis+(1 if branch == 'left' else 0)
    op = min if branch == 'left' else max
    raw[index] = op(raw[index], cut)
    normalized[index] = op(normalized[index], cut)
    normalized = [max(normalized[0], normalized[2]), normalized[1], normalized[2], min(normalized[3], normalized[1])]
    steps.append({'node': node, 'axis': axis, 'cut': cut, 'branch': branch, 'next_ref': nextref,
                  'raw_after': raw[:], 'normalized_after': normalized[:]})
assert raw == normalized == row[:4]
concrete_path = PREFIX + 'F031ConcretePartitionAcceptance20261208/P4AOriginalCompactConcretePartition.lean'
concrete_bytes = git_read(concrete_path)
tail = concrete_bytes.decode().split('def tailRows_229 : List Bounds := [', 1)[1].split(']', 1)[0]
literals = [[int(x) for x in m.split(',')] for m in re.findall(r'⟨([^⟩]+)⟩', tail)]
assert literals[16] == row[:4]

validation, vpin = load_receipt('VALIDATION.json')
checkpoint, cpin = load_receipt('CHECKPOINT.json')
imports, ipin = load_receipt('IMPORT_IDENTITY.json')
scope_binding, sbpin = load_receipt('SCOPE_VALIDATION_BINDING.json')
publication, pubpin = load_receipt('PUBLICATION_STATUS.json')
assert validation['status'] == 'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW54_D10_REUSE_AND_PREFIX17_CONSUMERS'
assert len(validation['phases']) == 6 and all(p['exit_code'] == 0 for p in validation['phases'])
assert len(checkpoint['phases']) == 5 and all(p['exit_code'] == 0 for p in checkpoint['phases'])
assert checkpoint['status'] == 'DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS'
assert validation['scope']['covered_trial2_row_ids'] == [x[0] for x in first19[:17]]
assert validation['scope']['remaining_dfs_integrals'] == 11291
assert validation['scope']['next_source_row_id'] == 15
assert imports['count'] == len(imports['project_objects']) == 94
assert imports['prior_round_pins_matched'] == 92
assert checkpoint['actual_import_object_hashes_matched'] == 94 and checkpoint['shared_imports_borrowed'] == 92
assert checkpoint['old_objects_rebuilt'] == 0 and not checkpoint['standalone_complete_environment']
assert scope_binding['status'] == 'PASS_SOURCE_REVIEW_BOUND_TO_ACTUAL_STRICT_KERNEL_DAG_AXIOM_IMPORT_EVIDENCE'
assert publication['publication_status'] == 'BLOCKED_BY_PRIOR_AUTOMATIC_APPROVAL_REVIEW'
assert not publication['publication_attempted_this_turn'] and not publication['retry_or_alternate_publication_attempted']
for obj in validation['new_objects']:
    data = git_read(PREV_REL + obj['module'].split('.')[-1] + '.lean')
    assert len(data) == obj['source_bytes'] and sha(data) == obj['source_sha256']
prefix_source = git_read(PREV_REL + 'P4AOriginalCompactPrefix17Split.lean').decode()
assert 'originalCompactThirdCorrection ≤ q80 2435542480308578498 +' in prefix_source
dag_bytes = git_read(PREV_REL + 'declaration-dag.json.gz')
assert sha(dag_bytes) == validation['dag']['dag_gzip_sha256']
dag = json.loads(gzip.decompress(dag_bytes))
nodes = {n['name']: n for n in dag['nodes']}
root = validation['dag']['final_bound_root']
assert root == 'ImbalancedChen.P4AOriginalCompactPrefix17Split.originalCompactThird_le_prefix17_add_fixed_dfs_drop17'
reached, todo = set(), [root]
while todo:
    name = todo.pop()
    if name in reached:
        continue
    reached.add(name)
    node = nodes.get(name, {})
    todo.extend(node.get('type_edges', []))
    todo.extend(node.get('value_edges', []))
assert not validation['dag']['project_axioms'] and not validation['dag']['forbidden_reachable']
assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in validation['axioms'].values())
prior_screen_bytes = git_read(PREV_REL + 'ROW54_REUSE_SCREEN.json')
prior_screen = json.loads(prior_screen_bytes)
object_by_module = {o['module']: o for o in imports['project_objects']}
for pin in prior_screen['reuse']['supplier_pins']:
    name = pin['name']
    assert name in reached and nodes[name]['module'] == pin['owner']
    obj = object_by_module[pin['owner']]
    assert obj['sha256'] == pin['object_sha256'] and obj['bytes'] == pin['object_bytes']

D9 = 'ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d9_le'
D95 = 'ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95.actual_d95_le'
D10 = 'ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.actual_d10_le'
D7 = 'ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d7_le'
required = [p['name'] for p in prior_screen['reuse']['supplier_pins'] if p['name'] not in {
    D10, 'ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailInner_literal'}]
required += [D9, 'ImbalancedChen.actualSieveGap_eq_source']
assert len(required) == len(set(required))
supplier_pins = []
for name in required:
    assert name in reached
    owner = nodes[name]['module']
    obj = object_by_module[owner]
    supplier_pins.append({'name': name, 'owner': owner, 'object_sha256': obj['sha256'],
                          'object_bytes': obj['bytes'], 'reachable_in_prefix17': True,
                          'required_for_selected_new_numeric_route': True})

supplier_sources = []
for evidence, module, name, integer, point in [
    ('F031Prefix12D7D9Acceptance20261208', 'P2OriginalCompactPrimitive2DRow11D7D9', D9, 4341968680965807, '9'),
    ('F031Prefix10D95Acceptance20261208', 'P2OriginalCompactPrimitive2DRow6D95', D95, 744169601899728, '19/2')]:
    sp = PREFIX + evidence + '/' + module + '.lean'
    vp = PREFIX + evidence + '/VALIDATION.json'
    src, receipt_bytes = git_read(sp), git_read(vp)
    receipt = json.loads(receipt_bytes)
    full_module = 'ImbalancedChen.' + module
    accepted = next(o for o in receipt['new_objects'] if o['module'] == full_module)
    assert all(p['exit_code'] == 0 for p in receipt['phases'])
    assert len(src) == accepted['source_bytes'] and sha(src) == accepted['source_sha256']
    imported = object_by_module[full_module]
    assert imported['sha256'] == accepted['object_sha256'] and imported['bytes'] == accepted['object_bytes']
    short = name.rsplit('.', 1)[1]
    decl_type = src.decode().split('theorem ' + short + ' :', 1)[1].split(':= by', 1)[0].strip()
    assert f'actualSieveGap ({point} : ℝ)' in decl_type and f'q80 {integer}' in decl_type
    supplier_sources.append({'declaration': name, 'type': decl_type, 'source': identity(sp, src, git_commit=HEAD),
                             'acceptance_receipt': identity(vp, receipt_bytes, git_commit=HEAD),
                             'accepted_object_sha256': accepted['object_sha256'],
                             'accepted_object_bytes': accepted['object_bytes'], 'still_pinned_in_prefix17': True})
arithmetic_path = PREFIX + 'F031Leaf0Tail20261207/P2OriginalCompactPrimitive2DLeaf0TailArithmetic.lean'
arithmetic_bytes = git_read(arithmetic_path)
assert sha(arithmetic_bytes) == 'c03d899824b29c5e0a7638a0c8b96c82e22717d72ce81676c101530f3b22cd6a'

G10, G95, G9, G7 = 1053377669279429, 744169601899728, 4341968680965807, 3393575077785067821
I0, N0 = 38630362268565331, 16125661723914382
ratio0, W0 = F(1617,1024), F(59300,1617)
W, Wcore, Wfringe = 1/z0-1/zmax, 1/z0-1/zcore, 1/zcore-1/zmax
gate, core_gate = A0/zmax+C0, A0/zcore+C0
capmax = F(153,256)-F(3,8)*z0
assert A0 == F(24239,51200) and C0 == F(-11,8)
assert A0 >= 0 and x1 <= F(25,128) and capmax <= theta
assert gate == F(168711,18328) and 9 <= gate < F(19,2) < 10
assert core_gate == F(87617,6792) and core_gate >= 10
assert x1/x0 <= ratio0 and y1/y0 <= ratio0
assert W == F(177900,2291) and W > 2*W0 and W == Wcore+Wfringe
selected_inner_product = W*G9
assert selected_inner_product <= 9*I0
# 18 is the least integer multiplier in this fixed log0/old-outer template.
assert F(17,2)*I0 < selected_inner_product
candidate = 18*N0
assert candidate == 290261911030458876
split_inner_product = Wcore*G95+Wfringe*G9
assert split_inner_product <= F(5,2)*I0 and 2*I0 < split_inner_product
split_candidate = 5*N0
assert split_candidate == 80628308619571910
existing_endpoints = []
for point, gap, name in [(F(10), G10, D10), (F(19,2), G95, D95), (F(9), G9, D9), (F(7), G7, D7)]:
    assert name in reached
    existing_endpoints.append({'point': str(point), 'accepted_q80_upper': gap,
                               'whole_leaf_gate_valid': gate >= point, 'core_gate_valid': core_gate >= point,
                               'existing_declaration': name, 'DAG_owner': nodes[name]['module']})

old_ids = [x[0] for x in first19[:17]]
old_original = sum(int(trial['leaves'][i][4]) for i in old_ids)
accepted_prefix = 2435542480308578498
original_whole = int(trial['upper_numerator'])
whole = original_whole+accepted_prefix-old_original
assert old_original == 1581238162006351134 and whole == 144431061021129350376320
margin = F(trial['conditional_G1to4_margin_exact'])-F(accepted_prefix-old_original,Q)
assert str(margin) == '500844578733777610183567058247576949481219/147591355096220122794678061909935321513984000000'
original_charge = int(row[4])
new_delta = candidate-original_charge
new_margin = margin-F(new_delta,Q)
cap = F(original_charge)+margin*Q
max_strict = -(-cap.numerator//cap.denominator)-1
assert max_strict == 4158481318924939908
assert new_margin > 0 and margin-F(max_strict-original_charge,Q) > 0
assert margin-F(max_strict+1-original_charge,Q) <= 0
assert accepted_prefix+candidate == 2725804391339037374
assert whole+new_delta == 144431295236735014372135

four_path = 'ImbalancedChen/P4AAll22ActualCompactPositiveBinding.lean'
four_bytes = git_read(four_path)
four_receipt_path = PREFIX + 'F031ActualRootSplit/receipt.json'
four_receipt_bytes = git_read(four_receipt_path)
four_receipt = json.loads(four_receipt_bytes)
four_module = next(m for m in four_receipt['modules'] if m['module'] == 'P4AAll22ActualCompactPositiveBinding')
assert sha(four_bytes) == four_module['source_sha256'] == prior_screen['source_derivation']['four_cost_source']['sha256']
assert four_module['normal'] == four_module['kernel'] == 'PASS'
source_derivation = copy.deepcopy(prior_screen['source_derivation'])
source_derivation['review_reuse'] = 'Reuse the valid pinned manuscript/full-domain cost/recovery review from ID14 and ID54; only changed ID15 facts are screened. The same four-cost source still matches its accepted historical receipt.'
source_derivation['four_cost_source'] = identity(four_path, four_bytes, git_commit=HEAD)
source_derivation['four_cost_acceptance_receipt'] = identity(four_receipt_path, four_receipt_bytes, git_commit=HEAD)

witness = [(x0+x1)/2, (y0+y1)/2, z0]
assert z0 <= witness[1] <= witness[0] and witness[0]+witness[1]+3*z0 <= theta
old_regions = [
    [F(1,100),F(849,25600),F(1,100),F(849,25600)],
    [F(849,25600),F(721,12800),F(1,100),F(849,25600)],
    [F(849,25600),F(2291,51200),F(849,25600),F(2291,51200)],
    [F(2291,51200),F(721,12800),F(849,25600),F(2291,51200)],
    [F(2291,51200),F(721,12800),F(2291,51200),F(721,12800)],
    [F(721,12800),F(657,6400),F(1,100),F(1617,102400)],
    [F(721,12800),F(407,5120),F(1617,102400),F(221,10240)],
    [F(407,5120),F(657,6400),F(1617,102400),F(221,10240)],
    [F(721,12800),F(407,5120),F(221,10240),F(849,25600)],
    [F(407,5120),F(657,6400),F(221,10240),F(849,25600)]]
assert len(old_regions) == validation['scope']['total_grouped_and_single_certificates_consumed'] == 10
assert all(not (a <= witness[0] <= b and c <= witness[1] <= d) for a,b,c,d in old_regions)

routes = [
    {'id': 1, 'route': 'whole_original_leaf_existing_D9_and_old_outer_scalar', 'candidate_q80': candidate,
     'selected': True, 'strict_budget_sufficient': True,
     'unpaid': 'Fixed ID15 cap/gate, two log-ratio comparisons, one exact weighted-width comparison, actual leaf integral and prefix18 consumer; targeted strict/kernel/DAG/hash and delta restore.',
     'why': 'All suppliers are already accepted and pinned. One original leaf needs no slab split, endpoint certificate, log-value computation or new ceiling certificate.'},
    {'id': 2, 'route': 'original_two_pieces_existing_D95_core_D9_fringe', 'candidate_q80': split_candidate,
     'selected': False, 'strict_budget_sufficient': True,
     'weighted_width_gap': str(split_inner_product), 'old_inner_multiplier': '5/2',
     'weighted_comparison_slack': str(F(5,2)*I0-split_inner_product),
     'unpaid': 'Actual split at the original zcore, separate core/fringe pointwise estimates, integrability and aggregation before the same old outer scalar.',
     'why_not_selected': 'Smaller sufficient numerator but additional split wiring; the whole D9 route already has positive cumulative margin.'},
    {'id': 3, 'route': 'original_primitive_saved_candidate', 'candidate_q80': original_charge,
     'selected': False, 'strict_budget_sufficient': True,
     'unpaid': 'Actual frozen reader/query/primitive-to-saved-integer identity, compatible recovery and validation; total cost is still unknown.',
     'why_not_selected': 'The saved integer is a candidate charge, whereas the selected fixed majorant is supplied by existing accepted objects.'}]
assert len(routes) == 3
for route in routes:
    m = margin-F(route['candidate_q80']-original_charge,Q)
    assert m > 0
    route['conditional_margin'] = str(m)

record = {
    'status': 'EXACT_SOURCE_GEOMETRY_NUMERIC_REUSE_SCREEN_NOT_NEW_LEAN_ACCEPTANCE',
    'date_asia_shanghai': '2026-12-09', 'scope': 'A/F031 S1 b=3/4; only original ID15',
    'baseline_local_commit': HEAD,
    'baseline_prefix17_evidence': 'Accepted local prefix17 evidence; prior automatic publication block persists. This screen makes no publication attempt.',
    'reuse_of_valid_previous_review': {
        'screen': identity(PREV/'ROW54_REUSE_SCREEN.json',prior_screen_bytes,git_commit=HEAD),
        'same_manuscript_archive_producer_tree_original_kernel_and_coefficients': True,
        'changed_facts': ['Original ID15 is DFS position17 and tailRows_229[16].',
                          'New original XY/zcore/zmax; whole gate lies between9 and9.5 and width exceeds2*W0.',
                          'Whole D10/D95 shortcut fails. Already accepted D9 plus one weighted-width comparison suffices.',
                          'Current prefix17 bound and all prior replacements are included in the conditional budget.'],
        'unchanged_facts': ['Original basePlane remains the unique producer hull, with its original2pieces.',
                            'Actual coefficient4 and compactRegion/order/cube/cutoffs remain intact.',
                            'Old outer rounding/log arithmetic and accepted point suppliers are reused without rebuilding.',
                            'Full remainder, four-cost compatible recovery, gains/errors/density and F031/F037 closure stay open.'],
        'global_cost_review_reused': prior_screen['reuse_of_valid_previous_review']['global_cost_review_reused'],
        'old_actual_integral_bounds_are_not_new_geometric_coverage': True},
    'source_derivation': source_derivation,
    'frozen_source': {'archive': identity(archive_path,archive,git_commit=ARCHIVE_COMMIT),
                      'trial2': identity('trial2.json',trial_bytes), 'producer': identity('certify_compact_2d.py',producer),
                      'only_row_screened': 15, 'cached_selected_row_equal': True,
                      'scalar_constants': {'coordinate_denominator': DEN,'theta':str(theta),'mu':'25/128','rho':'19/96','delta':str(z0)}},
    'prior_accepted_evidence': {'validation':vpin,'checkpoint':cpin,'imports':ipin,'scope_binding':sbpin,
                               'publication':pubpin,'publication_status':publication['publication_status'],
                               'dag':identity(PREV/'declaration-dag.json.gz',dag_bytes,git_commit=HEAD),
                               'project_nodes':dag['project_node_count'],'final_project_nodes':validation['dag']['final_root_project_nodes'],
                               'actual_imports':imports['count'],'prior_pins':imports['prior_round_pins_matched'],
                               'scope':validation['scope']},
    'geometry': {'source_row':row,'source_id':15,'dfs_zero_based_position':17,'path':path,'path_steps':steps,
                 'raw_equals_normalized':True,'raw_xy':raw,'normalized_xy':normalized,'coordinate_denominator':DEN,
                 'rect':list(map(str,[x0,x1,y0,y1,z0,zmax])),
                 'fixed_literal_source':identity(concrete_path,concrete_bytes,git_commit=HEAD),
                 'fixed_literal_tailRows229_index':16,'tree':identity(tree_path,tree_bytes,git_commit=HEAD),
                 'original_hull_count':len(hull),'original_effective_pieces':pieces,'original_piece_count':row[5],
                 'zcore':str(zcore),'zmax':str(zmax),'new_z_cuts':0,'new_geometry':0,
                 'actual_region':'compactRegion intersect Icc(lower row15)(upperPoint row15)',
                 'full_box_is_not_actual_region':'zmax>y0; retain compactRegion, z<=y<=x, cube and cutoffs; enlarge only the nonnegative majorant.',
                 'actual_coefficient':4,'new_actual_region_witness':list(map(str,witness)),
                 'witness_outside_all_ten_previous_actual_contributions':True,
                 'next_source_id_identity_only':16,'next_source_dfs_zero_based_position_identity_only':18,
                 'next_source_path_identity_only':first19[18][1],
                 'next_source_gate_screened':False,'next_source_charge_screened':False,
                 'producer_scope':'Original pure Fraction geometry only; no Primitive, SieveTable or box numeric execution.'},
    'exact_conditions': {'A0':str(A0),'C0':str(C0),'gate':str(gate),'gate_minus_9':str(gate-9),
                         'gate_minus_19_over_2':str(gate-F(19,2)),'gate_minus_10':str(gate-10),
                         'core_gate':str(core_gate),'core_gate_minus_19_over_2':str(core_gate-F(19,2)),
                         'basePlane_upper':str(capmax),'theta_minus_cap_upper':str(theta-capmax),
                         'x1_le_mu_slack':str(F(25,128)-x1),
                         'xratio':str(x1/x0),'yratio':str(y1/y0),'old_ratio':str(ratio0),
                         'x_ratio_slack':str(ratio0-x1/x0),'y_ratio_slack':str(ratio0-y1/y0),
                         'z_inverse_width':str(W),'old_width':str(W0),'width_ratio':str(W/W0),
                         'twice_old_width_slack':str(2*W0-W),
                         'prior_whole_D10_D95_and_twice_width_shortcuts_valid':False,
                         'selected_weighted_width_gap':str(selected_inner_product),
                         'nine_old_inner':9*I0,'selected_weighted_comparison_slack':str(9*I0-selected_inner_product)},
    'reuse': {'Q':Q,'G9':G9,'old_D10_G_for_reference':G10,'old_inner_scalar':I0,'old_outer':N0,
              'old_outer_multiplier':18,'candidate_q80':candidate,
              'analytic_chain':'I15 <=4*Lx15*Ly15*W15*G9/Q <=36*L0^2*I0/Q =18*(2*L0^2*I0/Q) <=18*N0/Q',
              'direct_fixed_rational_inequality':'(177900/2291)*4341968680965807 <=9*38630362268565331',
              'new_ceiling_evaluation_required':False,'tailInner_literal_required_in_new_numeric_closure':False,
              'actual_d10_le_required_in_new_numeric_closure':False,
              'actual_d9_le_required_in_new_numeric_closure':True,
              'old_outer_rounding_tailLeaf_and_logWidth_required':True,
              'existing_endpoint_availability':existing_endpoints,'supplier_pins':supplier_pins,
              'supplier_source_and_accepted_object_bindings':supplier_sources,
              'old_scalar_source':identity(arithmetic_path,arithmetic_bytes,git_commit=HEAD),
              'new_gap_log_innerceil_outerceil_certificates':[0,0,0,0],
              'old_actual_integral_roots_not_a_source_of_new_geometric_coverage':True},
    'routes':routes,
    'conditional_budget': {'original_whole':original_whole,'original_prefix17':old_original,'accepted_prefix17':accepted_prefix,
                           'cumulative_delta':accepted_prefix-old_original,'current_whole':whole,'current_margin':str(margin),
                           'selected_original_charge':original_charge,'selected_replacement':candidate,'new_delta':new_delta,
                           'candidate_prefix18':accepted_prefix+candidate,'conditional_new_whole':whole+new_delta,
                           'conditional_new_margin':str(new_margin),'conditional_new_margin_display':float(new_margin),
                           'max_strict_replacement_integer':max_strict,
                           'margin_at_max':str(margin-F(max_strict-original_charge,Q)),
                           'margin_at_max_plus_one':str(margin-F(max_strict+1-original_charge,Q)),
                           'other_candidate_charges_and_G1to4_remain_conditional':True,
                           'actual_remainder_numeric_total_not_certified':True},
    'consumer': {'current_root':root,'candidate_root':'ImbalancedChen.P4AOriginalCompactPrefix18Split.originalCompactThird_le_prefix18_add_fixed_dfs_drop18',
                 'candidate_numeric_module':'ImbalancedChen.P2OriginalCompactPrimitive2DRow15D9',
                 'current_remainder_count':11291,'candidate_remainder_count':11290,
                 'previous_accepted_ids':old_ids,'candidate_accepted_ids':old_ids+[15],'new_unique_source_ids_if_accepted':[15],
                 'shape':'originalCompactThirdCorrection <=q80 2725804391339037374 + actual mapped integral sum over fixedRows.drop18',
                 'exact_split':'fixedRows.drop17 = [row15Bounds] ++ fixedRows.drop18; fixedRows.take18 = fixedRows.take17 ++ [row15Bounds]',
                 'whole_equality_required':True,'upper_bound_subtraction_forbidden':True,
                 'candidate_grouped_and_single_contributions':11,'original_F_and_S1_closures':0,'F031':'OPEN','F037':'OPEN'},
    'limits': {'new_Lean_written_by_screen':False,'new_Lean_compiled':False,'new_remote_jobs':0,'original_repo_edits':0,
               'publication_attempts':0,'publication_block_persists':True,'old_suppliers_rebuilt':0,
               'global_optimality_proved':False,'new_endpoint_or_grid_route_admitted':False,
               'cost_selection':'Lowest identified additional implementation burden among these3fixed-ID15 routes. Actual timings and global optimum unknown; no next-leaf numerical screening.'}}

notes = f'''# A/F031 原 ID15：固定原叶 D9 复用筛查

2026-12-09，Asia/Shanghai。仅继续原固定 DFS 的下一叶 **source ID15**。
本地已验收基线：`codex/p1a-line-a-20261130@{HEAD}`，证据 `F031Prefix17D10ReuseAcceptance20261209`。
本筛查只输出当前指定目录的三个文件；没有写仓库、编译、启动队列、恢复对象或尝试发布。
原自动审批发布阻断继续有效。全部新增数值和消费者结论仍待独立 Lean 验收。

## 1. 只重核变化事实

prefix17 的六个 strict/kernel 阶段、五个恢复/import/kernel 阶段均为 exit0。
本次重新核验三份接受源文件 SHA、DAG SHA、94个实际导入对象和92个旧 pin；
项目 DAG 为 {dag['project_node_count']} 节点，最终项目闭包为 {validation['dag']['final_root_project_nodes']} 节点。
所有选择的供应者在当前真实 type/value 闭包中可达。
D9、备选 D95 源码和历史验收 object SHA 也与当前实际导入 pin 相同。

原稿、全域成本与恢复审查沿用前轮有效结论：
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa:paper/release-20261106/en/numerical-appendix.tex`，
blob `428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
锚点仍为94行起的定向算术、176–196行的积分包围与完整负成本边界、198–225行的四成本/尾部。
本轮没有出现改变全域 primitive/cross/local/三维森林及兼容恢复成本判断的新证据，不重复开展这些旧任务。

真实 F031 四成本仍为 `U0=4/Theta+I1+I3,c+I3,t`。
当前 Git 中原四成本源码 SHA 与历史 strict/kernel PASS 收据相同：

```lean
actualCompactThird := originalCompactThirdCorrection
actualPositiveFour_le_certified_costs_add_actual_compact :
  actualPositiveFour ≤
    (2000 / 299 + 7179974843999672947 / 2^73 +
      319683857488126290909150567 / 2^111 : ℝ) + actualCompactThird
```

兼容四成本对象恢复、全部实际余项、增益、两份独立误差和密度组装仍开放。
旧验收不重新计作本轮新增成果。

## 2. 唯一原叶和原两段

```text
原行：{json.dumps(row,ensure_ascii=False)}
共同分母：{DEN}
DFS 零基位置：17
原路径：11306→11049→229→228→20→19→15→-16
固定字面位置：tailRows_229[16]
```

raw XY 与 normalized XY 最终严格相同；归一化没有增加覆盖。

```lean
row15 : Rect :=
  ⟨721/12800,407/5120,849/25600,2291/51200,1/100,2291/51200⟩
```

只重放冻结 producer 的纯 Fraction 几何函数，仍得到唯一
`basePlane=(153/256,0,0,-3/8)`，并保留原 `zcore=849/25600` 两段。

| 原 z 段 | old 参数门 | 倒数 z 宽 |
|---|---:|---:|
| core `[1/100,849/25600]` | `{core_gate}` | `{Wcore}` |
| fringe `[849/25600,2291/51200]` | `{gate}` | `{Wfringe}` |

真实域仍为 `compactRegion ∩ Icc (lower row15) (upperPoint row15)`，实际核系数 **4**。
整盒含 `z>y` 的点；保留 C/order/cube/cutoffs，只对非负 majorant 扩大积分域。
点 `(3477/51200,3989/102400,1/100)` 位于新的实际叶内，且不在此前十份实际贡献中。
旧原叶的实际积分上界不能提供新 ID15 的几何覆盖。

## 3. D10/D95 整叶门失败；已有 D9 足够

| 固定条件 | 精确值 |
|---|---:|
| `A0 / C0` | `{A0}` / `{C0}` |
| 整叶 old 参数门 | `{gate}` |
| 门减9 | `{gate-9}>0` |
| 门减9.5 | `{gate-F(19,2)}<0` |
| 门减10 | `{gate-10}<0` |
| basePlane 上界 | `{capmax}≤299/500` |
| x 比值 | `{x1/x0}≤1617/1024` |
| y 比值 | `{y1/y0}≤1617/1024` |
| x/y 比值余量 | `{ratio0-x1/x0}` / `{ratio0-y1/y0}` |
| 物理倒数宽 `W15` | `{W}` |
| `W15/W0` | `{W/W0}>2` |
| `2W0−W15` | `{2*W0-W}<0` |

因此前轮整叶 D10 和两倍宽度的快捷链均不能照搬；D95 整叶门也失败。
直接消费已经验收并在当前导入对象中存在的声明：

```lean
ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d9_le :
  actualSieveGap (9 : ℝ) / (2 * Real.exp Real.eulerMascheroniConstant) ≤
    q80 4341968680965807
```

沿用旧 outer 输入标量 `I0={I0}` 和输出 `N0={N0}`。
新的唯一固定算术比较为：

```text
(177900/2291) * 4341968680965807
  = {selected_inner_product}
  ≤ 9 * {I0} = {9*I0}
余量 = {9*I0-selected_inner_product} > 0。
```

这只是有理数不等式，没有计算新 ceil，也不需将 `tailInner_literal`
或 `actual_d10_le` 强制加入新数值根的可达性要求。
新数值根仍需真实到达 `actual_d9_le`、`outer_rounding_sound`、
`tailLeaf_literal`、`logWidth_values`、原核比较和真实 gap/source 声明。
令 `L0=log(1617/1024)`，直接得到拟议链：

```text
I15 ≤ 4*Lx15*Ly15*W15*G9/Q
    ≤ 36*L0^2*I0/Q
    = 18*(2*L0^2*I0/Q)
    ≤ 18*N0/Q，Q=2^80。
```

选择 **`q80 {candidate}`**。新增 gap 点/log 值/innerceil/outerceil 证书均为0。
18是这条固定旧 log/outer 模板中可用的最小整数倍，不是全局最优证明或成本结论。

## 4. 最多三条同域路线

| 路线 | 充分 Q80 整数 | 未付成本与选择 |
|---|---:|---|
| 原整叶 D9 + 旧 outer 标量 | `{candidate}` | 选择；固定原叶、门、两个 log 比较、一个带权宽度比较和真实消费者，无 slab split |
| 原 core D95 / fringe D9 | `{split_candidate}` | 预算充分，但要付原 zcore 的实际 split、两个贡献和聚合接线 |
| 原 primitive 保存候选 | `{original_charge}` | reader/query/primitive 与保存整数的真实绑定、兼容恢复和验收仍未付，成本未知 |

第二条路线只使用原有两段和原有两个点：core 门 `{core_gate}≥19/2`、fringe 门 `{gate}≥9`。
其带权宽度 `{split_inner_product}≤(5/2)*I0`，余量 `{F(5,2)*I0-split_inner_product}`，因此5倍旧 outer 足够。
第一条路线已保住累计严格余量，故不为减少 numerator 增加当前 split 接线。
选择只比较这三条固定 ID15 路线的新增实现负担；实际编译时间、全余域最优方案和总工期未知。

## 5. 累计条件预算与真实消费者

| 项目 | Q80 分子 |
|---|---:|
| 原前17项候选和 | `{old_original}` |
| 已验收 prefix17 | `{accepted_prefix}` |
| 已累计替换差额 | `{accepted_prefix-old_original}` |
| 当前条件 whole | `{whole}` |
| ID15 原候选 | `{original_charge}` |
| 选定替换 | `{candidate}` |
| 本轮差额 | `{new_delta}` |
| 候选 prefix18 | `{accepted_prefix+candidate}` |
| 替换后条件 whole | `{whole+new_delta}` |

本叶严格允许的最大整数为 `{max_strict}`；该点余量为正，加1后非正，精确数值保存于 JSON。
选定替换后的条件余量为：

```text
{new_margin}
≈{float(new_margin):.16g}。
```

其余候选收费和 G1–G4 仍是条件输入；此余量不是实际余项或 G 端点验收。
下一真实消费形状为：

```lean
originalCompactThirdCorrection ≤ q80 {accepted_prefix+candidate} +
  ((fixedRows.drop 18).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

必须保留独立完整等式、take18 对应、以及
`fixedRows.drop17 = [row15Bounds] ++ fixedRows.drop18`。
已验收 prefix17 与新 ID15 各消费一次；禁止上界相减或删除余项。
若验收成功，唯一新增源 ID 为15；既有 ID14、54 都保留，实际余项 **11291→11290**，
实际分组/单项贡献10→11，几何新增0，原 F/S1 新闭合0/0，F031/F037 继续 OPEN。

下一 source ID **16**，DFS 零基18，路径
`11306→11049→229→228→20→19→15→-17`，本轮只读取此身份；未筛查它的坐标、门、点表或收费。
'''

OUT.mkdir(parents=True, exist_ok=True)
json_path = OUT/'ROW15_REUSE_SCREEN.json'
notes_path = OUT/'ID15_SCREEN_NOTES.md'
json_path.write_text(json.dumps(record, ensure_ascii=False, indent=2)+'\n')
notes_path.write_text(notes)
print(json.dumps({'status':record['status'],'source_row':row,'selected_candidate':candidate,
                  'candidate_prefix18':accepted_prefix+candidate,'remaining_if_accepted':11290,
                  'conditional_margin':str(new_margin),'next_id_identity_only':16,
                  'files':[identity(f,f.read_bytes()) for f in [Path(__file__),json_path,notes_path]]},ensure_ascii=False))
