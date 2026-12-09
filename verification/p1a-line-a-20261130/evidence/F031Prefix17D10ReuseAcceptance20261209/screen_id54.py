#!/usr/bin/env python3
"""Read-only exact screening of original F031 source ID54, after prefix16.

This script never invokes Lean, a numerical table, or a remote task.  It reads
the frozen archive and current receipts; output is a candidate screen only.
"""
import ast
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
HEAD = '57858467c4681064c45f5611b1e9b3cc9178e85c'
ARCHIVE_COMMIT = '0342e015d83ae2f2afbec67770dc90fa1a4e64d3'
PREFIX = 'verification/p1a-line-a-20261130/evidence/'
PREV = REPO / PREFIX / 'F031Prefix16D10ReuseAcceptance20261209'
sha = lambda b: hashlib.sha256(b).hexdigest()

def git_read(path, ref=HEAD):
    return subprocess.check_output(['git', 'show', ref + ':' + path], cwd=REPO)

def identity(path, data, **extra):
    return dict(path=str(path), bytes=len(data), sha256=sha(data), **extra)

def load_receipt(name):
    data = (PREV / name).read_bytes()
    return json.loads(data), identity(PREV / name, data)

archive_path = PREFIX + 'F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz'
archive = git_read(archive_path, ARCHIVE_COMMIT)
assert sha(archive) == '326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989'
with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as tar:
    trial_bytes = tar.extractfile('trial2.json').read()
    producer = tar.extractfile('certify_compact_2d.py').read()
assert sha(trial_bytes) == '32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf'
assert sha(producer) == 'fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c'
trial = json.loads(trial_bytes)
row = trial['leaves'][54]
assert row == [64015564800,82669731840,17380147200,26707230720,'76988892617709237',2]
cached = json.loads(Path('/workspace/scratch/523c12d0c02e/f031_partition_work/trial2.json').read_text())
assert cached['leaves'][54] == row

# Only original pure geometry functions are replayed; the source's imports,
# Primitive/SieveTable classes, box numerical producer and main are not run.
function_names = {'v', 'cap_affine', 'max_hull', 'pieces'}
source_ast = ast.parse(producer)
selected_ast = [n for n in source_ast.body if
    (isinstance(n, ast.FunctionDef) and n.name in function_names) or
    (isinstance(n, ast.Assign) and any(isinstance(t,ast.Name) and t.id=='BRANCHES' for t in n.targets))]
assert len(selected_ast) == 5
env = {'F':F, 'mu':F(25,128)}
exec(compile(ast.Module(body=selected_ast,type_ignores=[]), '<pinned geometry only>', 'exec'), env)

Q = 2**80
DEN = 805306368000
theta, z0 = F(299,500), F(1,100)
x0,x1,y0,y1 = [F(n,DEN) for n in row[:4]]
zmax = min(y1,(theta-x0-y0)/3)
zcore = min(y0,(theta-x1-y1)/3,zmax)
hull = list(env['pieces'](x0,x1,y0,y1,z0,zmax,False))
assert hull == [(z0,zmax,(F(153,256),F(0),F(0),F(-3,8)))]
pieces = []
for zl,zh,p in hull:
    zs=[zl,zcore,zh] if zl<zcore<zh else [zl,zh]
    for lo,hi in zip(zs,zs[1:]):
        a,b,c,d = p
        A0=a+(b-1)*x1+(c-1)*y1
        C0=d-1
        pieces.append({'z_lower':str(lo),'z_upper':str(hi),'core':hi<=zcore,
                       'plane_abcd':list(map(str,p)),'A0':str(A0),'C0':str(C0),
                       'old_parameter_gate':str(A0/hi+C0),
                       'inverse_z_width':str(1/lo-1/hi)})
assert len(pieces) == row[5]

tree_path=PREFIX+'F031ResidualPartition20261208/closed-cut-tree.json.gz'
tree_bytes=git_read(tree_path)
assert sha(tree_bytes)=='4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31'
tree=json.loads(gzip.decompress(tree_bytes))
def dfs(ref,path):
    if ref<0:
        yield -ref-1,path+[ref]
    else:
        _,_,l,r=tree['nodes'][ref]
        yield from dfs(l,path+[ref]);yield from dfs(r,path+[ref])
walk=dfs(tree['root'],[])
first18=[next(walk) for _ in range(18)]
assert first18[16][0]==54
assert first18[17][0]==15
path=first18[16][1]
raw=[8053063680,159383552000,8053063680,159383552000]
normalized=raw[:]
steps=[]
for node,nextref in zip(path,path[1:]):
    axis,cut,left,right=tree['nodes'][node]
    branch='left' if nextref==left else 'right'
    assert nextref in [left,right]
    index=2*axis+(1 if branch=='left' else 0)
    op=min if branch=='left' else max
    raw[index]=op(raw[index],cut)
    normalized[index]=op(normalized[index],cut)
    normalized=[max(normalized[0],normalized[2]),normalized[1],normalized[2],min(normalized[3],normalized[1])]
    steps.append({'node':node,'axis':axis,'cut':cut,'branch':branch,'next_ref':nextref,
                  'raw_after':raw[:],'normalized_after':normalized[:]})
assert raw==normalized==row[:4]
concrete_path=PREFIX+'F031ConcretePartitionAcceptance20261208/P4AOriginalCompactConcretePartition.lean'
concrete_bytes=git_read(concrete_path)
concrete=concrete_bytes.decode()
tail=concrete.split('def tailRows_229 : List Bounds := [',1)[1].split(']',1)[0]
literals=[[int(x) for x in m.split(',')] for m in re.findall(r'⟨([^⟩]+)⟩',tail)]
assert literals[15]==row[:4]

validation,vpin=load_receipt('VALIDATION.json')
checkpoint,cpin=load_receipt('CHECKPOINT.json')
imports,ipin=load_receipt('IMPORT_IDENTITY.json')
scope_binding,sbpin=load_receipt('SCOPE_VALIDATION_BINDING.json')
assert all(p['exit_code']==0 for p in validation['phases'])
assert all(p['exit_code']==0 for p in checkpoint['phases'])
assert validation['scope']['covered_trial2_row_ids']==[x[0] for x in first18[:16]]
for obj in validation['new_objects']:
    data=(PREV/(obj['module'].split('.')[-1]+'.lean')).read_bytes()
    assert len(data)==obj['source_bytes'] and sha(data)==obj['source_sha256']
dag_bytes=(PREV/'declaration-dag.json.gz').read_bytes()
assert sha(dag_bytes)==validation['dag']['dag_gzip_sha256']
dag=json.loads(gzip.decompress(dag_bytes))
nodes={n['name']:n for n in dag['nodes']}
root=validation['dag']['final_bound_root']
reached=set(); todo=[root]
while todo:
    name=todo.pop()
    if name in reached:continue
    reached.add(name)
    node=nodes.get(name,{})
    todo.extend(node.get('type_edges',[]));todo.extend(node.get('value_edges',[]))
prior_screen_bytes=(PREV/'ROW14_REUSE_SCREEN.json').read_bytes()
prior_screen=json.loads(prior_screen_bytes)
required=[x['name'] for x in prior_screen['reuse']['supplier_pins']]
assert all(n in reached for n in required)
object_by_module={o['module']:o for o in imports['project_objects']}
supplier_pins=[]
for name in required:
    owner=nodes[name]['module'];obj=object_by_module[owner]
    supplier_pins.append({'name':name,'owner':owner,'object_sha256':obj['sha256'],
                          'object_bytes':obj['bytes'],'reachable_in_prefix16':True})

G,I0,N0=1053377669279429,38630362268565331,16125661723914382
L0=F(1617,1024);W0=F(59300,1617);W=1/z0-1/zmax
gate=A0/zmax+C0
capmax=F(153,256)-F(3,8)*z0
assert gate>=10 and A0>=0 and x1<=F(25,128) and capmax<=theta
assert x1/x0<=L0 and y1/y0<=L0 and W<=2*W0
assert F(668681894992131129186433,2**112)<=F(G,Q)
assert -(-(W0*G).numerator//(W0*G).denominator)==I0
candidate=4*N0
old_ids=[x[0] for x in first18[:16]]
old_original=sum(int(trial['leaves'][i][4]) for i in old_ids)
accepted_prefix=2371039833412920970
original_whole=int(trial['upper_numerator'])
whole=original_whole+accepted_prefix-old_original
assert whole==144431073507375072428029
margin=F(trial['conditional_G1to4_margin_exact'])-F(accepted_prefix-old_original,Q)
assert str(margin)=='499320199076827736572251582177439093481219/147591355096220122794678061909935321513984000000'
new_delta=candidate-int(row[4])
new_margin=margin-F(new_delta,Q)
cap=F(int(row[4]))+margin*Q
max_strict=-(-cap.numerator//cap.denominator)-1
assert new_margin>0 and margin-F(max_strict-int(row[4]),Q)>0
assert margin-F(max_strict+1-int(row[4]),Q)<=0

alternatives=[]
for point,gap,decl in [
    (F(19,2),744169601899728,'ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95.actual_d95_le'),
    (F(9),4341968680965807,'ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d9_le'),
    (F(7),3393575077785067821,'ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d7_le')]:
    assert decl in reached
    alternatives.append({'point':str(point),'accepted_q80':gap,'gate_valid':gate>=point,
                         'existing_declaration':decl,'same_old_gap_G_sufficient':gap<=G,
                         'actual_DAG_owner':nodes[decl]['module']})

four_path='ImbalancedChen/P4AAll22ActualCompactPositiveBinding.lean'
four_bytes=git_read(four_path)
four_receipt_path=PREFIX+'F031ActualRootSplit/receipt.json'
four_receipt_bytes=git_read(four_receipt_path)
four_receipt=json.loads(four_receipt_bytes)
four_module=next(m for m in four_receipt['modules'] if m['module']=='P4AAll22ActualCompactPositiveBinding')
assert sha(four_bytes)==four_module['source_sha256']
assert four_module['normal']==four_module['kernel']=='PASS'

witness=[(x0+x1)/2,(y0+y1)/2,z0]
assert z0<=witness[1]<=witness[0] and witness[0]+witness[1]+3*z0<=theta
# Existing original contributions have x1<=this x0, or y1<=this y0.
old_regions=[
    [F(1,100),F(849,25600),F(1,100),F(849,25600)],
    [F(849,25600),F(721,12800),F(1,100),F(849,25600)],
    [F(849,25600),F(2291,51200),F(849,25600),F(2291,51200)],
    [F(2291,51200),F(721,12800),F(849,25600),F(2291,51200)],
    [F(2291,51200),F(721,12800),F(2291,51200),F(721,12800)],
    [F(721,12800),F(657,6400),F(1,100),F(1617,102400)],
    [F(721,12800),F(407,5120),F(1617,102400),F(221,10240)],
    [F(407,5120),F(657,6400),F(1617,102400),F(221,10240)],
    [F(721,12800),F(407,5120),F(221,10240),F(849,25600)]]
assert all(not (a<=witness[0]<=b and c<=witness[1]<=d) for a,b,c,d in old_regions)

record={
 'status':'EXACT_SOURCE_GEOMETRY_NUMERIC_REUSE_SCREEN_NOT_NEW_LEAN_ACCEPTANCE',
 'date_asia_shanghai':'2026-12-09','scope':'A/F031 S1 b=3/4; only original ID54',
 'baseline_local_commit':HEAD,
 'baseline_prefix16_evidence':'Accepted locally committed prefix16 evidence; GitHub push was rejected and no publication is attempted by this screen.',
 'reuse_of_valid_previous_review':{
     'screen':identity(PREV/'ROW14_REUSE_SCREEN.json',prior_screen_bytes),
     'same_manuscript_archive_producer_tree_original_kernel_and_coefficients':True,
     'changed_facts':['Next original source ID54, DFS position16, right x child of original node13.',
                      'New x bounds407/5120 and657/6400; A0=11823/25600; old gate28415/2264; xratio2628/2035.',
                      'Prior prefix16 bound and cumulative candidate replacement budget are now the baseline.'],
     'unchanged_facts':['Same y,z endpoints as original ID14; same zcore, zmax and width comparison.',
                        'Same basePlane and original two-piece geometry; actual coefficient4, C/order/cube/cutoffs.',
                        'Same accepted D10 and old inner/outer scalar path; no new point/log/ceil table.',
                        'Original four-cost compatible object recovery and full remainder/gain/error/density obligations stay open.'],
     'old_ID14_integral_bound_is_not_geometric_coverage_for_ID54':True,
     'global_cost_review_reused':'Prior valid whole-domain/primitive/cross/local/three-dimensional forest cost boundaries are unchanged. No new recovery endpoint, point-table availability or sufficient root closure is inferred.'},
 'source_derivation':{
     'manuscript_repository':'UyNewNas/chen-imbalanced-semiprimes',
     'manuscript_commit':'b09e5791235ea2249ebc100db9d728251b276efa',
     'manuscript_path':'paper/release-20261106/en/numerical-appendix.tex',
     'manuscript_blob':'428e5fb4cd92b01b72119d795b8eeb01c67e3ccd',
     'review_reuse':'Exact pinned manuscript was read in the ID14 review. Reuse that unchanged source derivation; current four-cost source hash still matches its accepted historical receipt. No external theorem search or manuscript refetch.',
     'anchors':{'directed_arithmetic':'lines94ff, outward upper bounds and positive denominators',
                'integral_enclosure':'lines176-196, rational boxes, kernel-factor majorants and complete negative-cost boundary contributions',
                'upper_density':'lines198-225, U0=4/Theta+I1+I3,c+I3,t; compact z>=1/100 and complementary full tail'},
     'four_cost_source':identity(four_path,four_bytes,git_commit=HEAD),
     'four_cost_acceptance_receipt':identity(four_receipt_path,four_receipt_bytes,git_commit=HEAD),
     'four_cost_historical_object':four_module,
     'four_cost_declaration':'ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact',
     'four_cost_type':'actualPositiveFour <= (2000/299 + 7179974843999672947/2^73 + 319683857488126290909150567/2^111 : Real) + actualCompactThird',
     'actualCompactThird':'OriginalThirdFiniteReserveSourceOnly.originalCompactThirdCorrection',
     'actualPositiveFour':'4/thirdPrefixTheta + actualFirstIntegral + actualCompactThird + actualOriginalThirdTail',
     'current_compatible_four_cost_objects_restored':False,
     'boundary':'Historical source acceptance retained; current root consumer cannot be claimed compiled with this new prefix until compatible objects and real assembly are actually accepted.'},
 'frozen_source':{'archive':identity(archive_path,archive,git_commit=ARCHIVE_COMMIT),
                  'trial2':identity('trial2.json',trial_bytes),'producer':identity('certify_compact_2d.py',producer),
                  'only_row_screened':54,'cached_selected_row_equal':True,
                  'scalar_constants':{'coordinate_denominator':DEN,'theta':str(theta),'mu':'25/128','rho':'19/96','delta':str(z0)}},
 'prior_accepted_evidence':{'validation':vpin,'checkpoint':cpin,'imports':ipin,'scope_binding':sbpin,
                            'dag':identity(PREV/'declaration-dag.json.gz',dag_bytes),
                            'project_nodes':dag['project_node_count'],'final_project_nodes':validation['dag']['final_root_project_nodes'],
                            'actual_imports':imports['count'],'prior_pins':imports['prior_round_pins_matched'],
                            'scope':validation['scope']},
 'geometry':{'source_row':row,'source_id':54,'dfs_zero_based_position':16,'path':path,'path_steps':steps,
             'raw_equals_normalized':True,'coordinate_denominator':DEN,'rect':list(map(str,[x0,x1,y0,y1,z0,zmax])),
             'fixed_literal_source':identity(concrete_path,concrete_bytes,git_commit=HEAD),
             'fixed_literal_tailRows229_index':15,'tree':identity(tree_path,tree_bytes,git_commit=HEAD),
             'original_hull_count':len(hull),'original_effective_pieces':pieces,'original_piece_count':row[5],
             'zcore':str(zcore),'zmax':str(zmax),'new_z_cuts':0,'new_geometry':0,
             'actual_region':'compactRegion intersect Icc(lower row54)(upperPoint row54)',
             'full_box_is_not_actual_region':'zmax>y0; retain C, z<=y<=x, cube and cutoffs; enlarge only the nonnegative majorant.',
             'actual_coefficient':4,'new_actual_region_witness':list(map(str,witness)),
             'witness_outside_all_nine_previous_actual_contributions':True,
             'next_source_id_identity_only':15,'next_source_gate_screened':False,
             'producer_scope':'Original pure Fraction functions only; no Primitive, SieveTable or box numeric execution.'},
 'exact_conditions':{'A0':str(A0),'C0':str(C0),'gate':str(gate),'gate_minus_10':str(gate-10),
                     'basePlane_upper':str(capmax),'theta_minus_cap_upper':str(theta-capmax),
                     'x1_le_mu_slack':str(F(25,128)-x1),
                     'xratio':str(x1/x0),'yratio':str(y1/y0),'old_ratio':str(L0),
                     'x_ratio_slack':str(L0-x1/x0),'y_ratio_slack':str(L0-y1/y0),
                     'z_inverse_width':str(W),'old_width':str(W0),'width_ratio':str(W/W0),'twice_old_width_slack':str(2*W0-W)},
 'reuse':{'Q':Q,'G':G,'old_inner':I0,'old_outer':N0,'old_outer_multiplier':4,
          'exact_D10_upper':'668681894992131129186433/2^112','candidate_q80':candidate,
          'analytic_chain':'I54 <=4*Lx14*Ly14*W54*G/Q <=8*L0^2*I0/Q =4*(2*L0^2*I0/Q) <=4*N0/Q',
          'existing_lower_endpoint_suppliers':alternatives,'supplier_pins':supplier_pins,
          'new_gap_log_innerceil_outerceil_certificates':[0,0,0,0],
          'old_actual_integral_roots_not_a_source_of_new_geometric_coverage':True},
 'routes':[
   {'id':1,'route':'whole_original_leaf_D10_old_scalar_majorant','candidate_q80':candidate,'selected':True,
    'unpaid':'Fixed ID54 cap/gate, two log-ratio comparisons, z-width comparison, actual leaf integral and prefix17 consumer; targeted strict/kernel/DAG/hash and delta restore.',
    'why':'The existing accepted row14 proof pattern and exact current inputs suffice without new point/log/ceil certificates or additional split connection.'},
   {'id':2,'route':'original_core_fringe_split_with_same_D10_and_old_scalar','candidate_q80':candidate,'selected':False,
    'strict_budget_sufficient':True,'unpaid':'Additional actual slab split and two contributions before the same total-width bound.',
    'why_not_selected':'Same sufficient bound; adds split/integrability/aggregation wiring with no current budget need.'},
   {'id':3,'route':'original_primitive_saved_candidate','candidate_q80':int(row[4]),'selected':False,
    'strict_budget_sufficient':True,'unpaid':'Actual frozen reader/query/primitive-to-saved-integer identity and compatible restoration/validation; total cost unknown.',
    'why_not_selected':'Stored candidate integer is not actual integral acceptance; current original majorant is directly supplied by existing accepted objects.'}],
 'conditional_budget':{'original_whole':original_whole,'original_prefix16':old_original,'accepted_prefix16':accepted_prefix,
                       'cumulative_delta':accepted_prefix-old_original,'current_whole':whole,'current_margin':str(margin),
                       'selected_original_charge':int(row[4]),'selected_replacement':candidate,'new_delta':new_delta,
                       'candidate_prefix17':accepted_prefix+candidate,'conditional_new_whole':whole+new_delta,
                       'conditional_new_margin':str(new_margin),'conditional_new_margin_display':float(new_margin),
                       'max_strict_replacement_integer':max_strict,
                       'margin_at_max':str(margin-F(max_strict-int(row[4]),Q)),
                       'margin_at_max_plus_one':str(margin-F(max_strict+1-int(row[4]),Q)),
                       'other_candidate_charges_and_G1to4_remain_conditional':True,
                       'actual_remainder_numeric_total_not_certified':True},
 'consumer':{'current_root':root,'candidate_root':'ImbalancedChen.P4AOriginalCompactPrefix17Split.originalCompactThird_le_prefix17_add_fixed_dfs_drop17',
              'current_remainder_count':11292,'candidate_remainder_count':11291,
              'shape':'originalCompactThirdCorrection <=q80 2435542480308578498 + actual mapped integral sum over fixedRows.drop17',
              'exact_split':'fixedRows.drop16 = [row54Bounds] ++ fixedRows.drop17; fixedRows.take17 = fixedRows.take16 ++ [row54Bounds]',
              'whole_equality_required':True,'upper_bound_subtraction_forbidden':True,'original_F_and_S1_closures':0,'F031':'OPEN','F037':'OPEN'},
 'limits':{'new_Lean_written_by_screen':False,'new_Lean_compiled':False,'new_remote_jobs':0,'original_repo_edits':0,
           'publication_attempts':0,
           'old_suppliers_rebuilt':0,'global_optimality_proved':False,'new_endpoint_or_grid_route_admitted':False,
           'cost_selection':'Lowest identified additional implementation burden among these three fixed-ID54 routes; actual timings and global optimum unknown.'}}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'ROW54_REUSE_SCREEN.json').write_text(json.dumps(record,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':record['status'],'source_row':row,'candidate':candidate,
                  'prefix17':accepted_prefix+candidate,'remaining':11291,
                  'conditional_margin':str(new_margin),'source_path':path,'next_id':15,
                  'output':str(OUT/'ROW54_REUSE_SCREEN.json')},ensure_ascii=False))
