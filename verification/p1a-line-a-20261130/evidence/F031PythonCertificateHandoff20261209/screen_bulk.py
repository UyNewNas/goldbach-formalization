#!/usr/bin/env python3
"""Bounded F031 original-tree method screen. No Lean/table production/queue.

Enumerates the frozen domain's existing tree once. Exact geometry proves a
necessary endpoint-gate obstruction before testing the few surviving nodes.
Only this directory is written; original archived candidate charges remain
conditional. No full fine table is rebuilt or inferred from whole totals.
"""
import ast
import gzip
import hashlib
import io
import json
import subprocess
import tarfile
from fractions import Fraction as F
from pathlib import Path

R = Path('/workspace/scratch/26b31f583672/a-repo')
O = Path(__file__).resolve().parent
assert O == Path('/workspace/scratch/26b31f583672/f031_bulk_screen')
HEAD = '7a3c133327281576f7c12bbdbff1cce2abe9314f'
ARCHIVE_COMMIT = '0342e015d83ae2f2afbec67770dc90fa1a4e64d3'
P = 'verification/p1a-line-a-20261130/evidence/'
BASE = P+'F031Prefix18D9ReuseAcceptance20261209/'
Q, DEN, theta, mu, z0 = 2**80, 805306368000, F(299,500), F(25,128), F(1,100)
I0, N0, ratio0 = 38630362268565331, 16125661723914382, F(1617,1024)
sha = lambda b: hashlib.sha256(b).hexdigest()


def read(path, ref=HEAD):
    return subprocess.check_output(['git','show',ref+':'+path],cwd=R)


def pin(path, raw, **kw):
    return dict(path=path,bytes=len(raw),sha256=sha(raw),**kw)


def ceil(x):
    return -(-x.numerator//x.denominator)


def encode(v):
    if isinstance(v,F): return str(v)
    raise TypeError(type(v).__name__)


ap=P+'F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz'
ar=read(ap,ARCHIVE_COMMIT)
assert sha(ar)=='326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989'
with tarfile.open(fileobj=io.BytesIO(ar),mode='r:gz') as t:
    tb=t.extractfile('trial2.json').read()
    pb=t.extractfile('certify_compact_2d.py').read()
    archive_members=[m.name for m in t.getmembers()]
assert sha(tb)=='32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf'
assert sha(pb)=='fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c'
trial=json.loads(tb)
tp=P+'F031ResidualPartition20261208/closed-cut-tree.json.gz'
trb=read(tp)
assert sha(trb)=='4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31'
tree=json.loads(gzip.decompress(trb))
vraw,iraw,craw,sraw=[read(BASE+n) for n in ['VALIDATION.json','IMPORT_IDENTITY.json','CHECKPOINT.json','ROW15_REUSE_SCREEN.json']]
v,imports,checkpoint,previous=[json.loads(x) for x in [vraw,iraw,craw,sraw]]
assert v['status']=='STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW15_D9_REUSE_AND_PREFIX18_CONSUMERS'
assert len(v['phases'])==6 and all(p['exit_code']==0 for p in v['phases'])
assert all(p['exit_code']==0 for p in checkpoint['phases'])
assert v['scope']['remaining_dfs_integrals']==11290
assert imports['count']==96 and imports['prior_round_pins_matched']==94
bound_src=read(BASE+'P4AOriginalCompactPrefix18Split.lean').decode()
assert 'originalCompactThirdCorrection ≤ q80 2725804391339037374 +' in bound_src
dagb=read(BASE+'declaration-dag.json.gz')
assert sha(dagb)==v['dag']['dag_gzip_sha256']
dag=json.loads(gzip.decompress(dagb));dn={n['name']:n for n in dag['nodes']}
seen,todo=set(),[v['dag']['final_bound_root']]
while todo:
    name=todo.pop()
    if name in seen:continue
    seen.add(name)
    if name in dn:todo+=dn[name]['type_edges']+dn[name]['value_edges']
objects={o['module']:o for o in imports['project_objects']}
for item in previous['reuse']['supplier_pins']:
    assert item['name'] in seen
    obj=objects[item['owner']]
    assert obj['sha256']==item['object_sha256'] and obj['bytes']==item['object_bytes']

selected=[]
for n in ast.parse(pb).body:
    if (isinstance(n,ast.FunctionDef) and n.name in {'v','cap_affine','max_hull','pieces'}) or (
       isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='BRANCHES' for t in n.targets)):
        selected.append(n)
assert len(selected)==5
env={'F':F,'mu':mu}
exec(compile(ast.Module(body=selected,type_ignores=[]),'<frozen pure geometry>','exec'),env)
BRANCHES=env['BRANCHES']
base=(F(153,256),F(0),F(0),F(-3,8))

# Complete original tree: all normalized leaves match the frozen original rows.
ids=[];records={}


def visit(ref,raw,bounds,path):
    start=len(ids)
    if ref<0:
        sid=-ref-1;ids.append(sid)
        assert bounds==trial['leaves'][sid][:4]
    else:
        axis,cut,l,r=tree['nodes'][ref]
        for child,low in [(l,True),(r,False)]:
            rb,nb=raw[:],bounds[:];j=2*axis+(1 if low else 0);op=min if low else max
            rb[j]=op(rb[j],cut);nb[j]=op(nb[j],cut)
            nb=[max(nb[0],nb[2]),nb[1],nb[2],min(nb[3],nb[1])]
            visit(child,rb,nb,path+[ref])
    records[ref]={'ref':ref,'dfs_start':start,'dfs_end':len(ids),'count':len(ids)-start,
                  'raw_bounds':raw,'normalized_bounds':bounds,'path':path+[ref]}


rb=[8053063680,159383552000,8053063680,159383552000]
visit(tree['root'],rb[:],rb[:],[])
assert len(ids)==len(set(ids))==len(trial['leaves'])==11308
assert sorted(ids)==list(range(11308))
assert ids[:18]==v['scope']['covered_trial2_row_ids']
prefix=[0]
for sid in ids:prefix.append(prefix[-1]+int(trial['leaves'][sid][4]))
assert prefix[-1]==int(trial['upper_numerator'])
accepted=2725804391339037374
whole=prefix[-1]+accepted-prefix[18]
margin=F(trial['conditional_G1to4_margin_exact'])-F(accepted-prefix[18],Q)
assert whole==144431295236735014372135
assert margin==F('472250435020600551769084564226927989481219/147591355096220122794678061909935321513984000000')
budget_q80=margin*Q


def geometry(rec):
    x0,x1,y0,y1=[F(n,DEN) for n in rec['normalized_bounds']]
    zh=min(y1,(theta-x0-y0)/3)
    assert 0<x0<x1 and 0<y0<y1 and y0<=x0 and y1<=x1 and z0<zh
    ideal=(theta-x1-y1)/zh-1
    zphysical=min(y1,(theta-x1-y1)/3)
    assert z0<zphysical<=zh
    result={'rect':[x0,x1,y0,y1,z0,zh],'ideal_full_box_old_gate':ideal,
            'actual_corner_z_max':zphysical,'necessary_D7_gate_pass':ideal>=7}
    if ideal<7:
        # An actual-domain point with new<7 also has old<=new<7, for ANY cap<=theta.
        threshold=(theta-x1-y1)/8
        assert z0<threshold<zphysical
        zw=(threshold+zphysical)/2
        newarg=(theta-x1-y1-zw)/zw
        assert z0<zw<zh and zw<=y1<=x1 and x1+y1+3*zw<theta and 2<newarg<7
        result['actual_domain_endpoint_obstruction_witness']=[x1,y1,zw]
        result['witness_new_argument']=newarg
        result['witness_old_argument_upper']=newarg
    return result


endpoints=[
    (F(10),F(668681894992131129186433,2**32),'D10',
     'ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.actual_d10_le'),
    (F(19,2),F(744169601899728),'D95',
     'ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95.actual_d95_le'),
    (F(9),F(4341968680965807),'D9',
     'ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d9_le'),
    (F(7),F(3393575077785067821),'D7',
     'ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9.actual_d7_le')]
supplier_pins=[]
for pt,g,label,name in endpoints:
    assert name in seen
    owner=dn[name]['module'];obj=objects[owner]
    supplier_pins.append({'name':name,'point':pt,'effective_q80_upper':g,'label':label,
                          'owner':owner,'object_sha256':obj['sha256'],'object_bytes':obj['bytes']})


def upper(rect,plane):
    a,b,c,d=plane;x0,x1,y0,y1,zl,zh=rect
    return a+b*(x1 if b>=0 else x0)+c*(y1 if c>=0 else y0)+d*(zh if d>=0 else zl)


def diff(a,b):return tuple(x-y for x,y in zip(a,b))


def witnesses(rect,p):
    x0,x1,y0,y1,zl,zh=rect
    if p[1]>1 or p[2]>1 or upper(rect,p)>theta:return []
    ans=[]
    if x1<=mu:
        if upper(rect,diff(p,base))<=0:ans.append('base')
        for b,c,d in BRANCHES:
            rise=(F(1,2),F(b,2),F(c,2),F(d,2))
            fall=(F(57,64),-F(3*b,2),-F(3*c,2),-F(3*d,2))
            if upper(rect,diff(p,rise))<=0 and upper(rect,diff(p,fall))<=0:
                ans.append('tent'+str((b,c,d)))
    if mu<=x0 and upper(rect,diff(p,(F(57,64),F(-3,2),F(0),F(0))))<=0:
        ans.append('above')
    return ans


def point_for_gate(gate):
    choices=[(g,pt,label,name) for pt,g,label,name in endpoints if pt<=gate]
    return min(choices) if choices else None


def log_power(r):
    n=0
    while ratio0**n<r:n+=1
    assert n>0 and ratio0**n>=r
    return n


def charge(rec,g,weighted,detail):
    x0,x1,y0,y1,zl,zh=g['rect']
    nx,ny=log_power(x1/x0),log_power(y1/y0)
    multiplier=ceil(2*nx*ny*weighted/I0)
    assert 2*nx*ny*weighted<=multiplier*I0
    n=multiplier*N0
    orig=prefix[rec['dfs_end']]-prefix[rec['dfs_start']]
    m=margin-F(n-orig,Q)
    return {'q80_bound':n,'old_outer_multiplier':multiplier,'weighted_width_gap':weighted,
            'old_scalar_comparison_slack':multiplier*I0-2*nx*ny*weighted,
            'logX_power':nx,'logY_power':ny,'x_ratio':x1/x0,'y_ratio':y1/y0,
            'old_ratio_power_x_slack':ratio0**nx-x1/x0,'old_ratio_power_y_slack':ratio0**ny-y1/y0,
            'original_candidate_sum':orig,'replacement_delta':n-orig,'conditional_margin':m,
            'budget_sufficient':m>0,**detail}


def method1(rec,g):
    if not g['necessary_D7_gate_pass']:return None
    x0,x1,y0,y1,zl,zh=g['rect']
    candidates=[]
    if x1<=mu:
        candidates=[base]+[env['cap_affine'](b,c,d,x0,x1,y0,y1,zl,zh) for b,c,d in BRANCHES]
    elif x0>=mu:
        candidates=[(F(57,64),F(-3,2),F(0),F(0)),(env['v'](x1),F(0),F(0),F(0))]
    options=[]
    for plane in set(candidates):
        ws=witnesses(g['rect'],plane)
        if not ws:continue
        a,b,c,d=plane;A=a+(b-1)*x1+(c-1)*y1;C=d-1
        gate=min(A/zl+C,A/zh+C);point=point_for_gate(gate)
        if point is None:continue
        gap,pt,label,name=point
        weighted=(1/zl-1/zh)*gap
        option=charge(rec,g,weighted,{'plane':plane,'cap_witness':ws[0],'cap_upper':upper(g['rect'],plane),
                      'A0':A,'C0':C,'gate':gate,'endpoint':label,'threshold':pt,'gap_q80':gap,
                      'supplier':name,'z_pieces':1,'new_XY_grid':False})
        options.append(option)
    return min(options,key=lambda d:(d['q80_bound'],d['endpoint'],str(d['plane']))) if options else None


def method2(rec,g):
    if not g['necessary_D7_gate_pass']:return None
    x0,x1,y0,y1,zl,zh=g['rect'];zc=min(y0,(theta-x1-y1)/3,zh)
    if x0<mu<x1:return None
    hull=list(env['pieces'](x0,x1,y0,y1,zl,zh,x0==y0 and x1==y1))
    parts=[];weighted=F(0)
    for l,h,plane in hull:
        zs=[l,zc,h] if l<zc<h else [l,h]
        for lo,hi in zip(zs,zs[1:]):
            rect=[x0,x1,y0,y1,lo,hi];ws=witnesses(rect,plane)
            assert ws
            a,b,c,d=plane;A=a+(b-1)*x1+(c-1)*y1;C=d-1
            gate=min(A/lo+C,A/hi+C);pt=point_for_gate(gate)
            if pt is None:return None
            gap,threshold,label,name=pt;w=(1/lo-1/hi)*gap;weighted+=w
            parts.append({'z_lower':lo,'z_upper':hi,'plane':plane,'cap_witness':ws[0],
                          'A0':A,'C0':C,'gate':gate,'endpoint':label,'threshold':threshold,
                          'gap_q80':gap,'weighted_width_gap':w,'supplier':name})
    assert sum((p['z_upper']-p['z_lower'] for p in parts),F(0))==zh-zl
    return charge(rec,g,weighted,{'parts':parts,'z_pieces':len(parts),'new_XY_grid':False,
         'source_rule':'Unchanged pure producer plane/slab rule applied to the existing original node bounds; no claim these parent slabs were already Lean accepted.'})


remaining={ref:rec for ref,rec in records.items() if rec['dfs_start']>=18}
survivors=[];blocked_leaves=[];blocked_nodes=[];hist={str(k):0 for k in [3,4,5,7,9,10]};hist['>=10']=0
for ref,rec in remaining.items():
    g=geometry(rec);rec['geometry']=g
    rec['original_candidate_sum']=prefix[rec['dfs_end']]-prefix[rec['dfs_start']]
    if ref<0:
        newarg=(theta-g['rect'][1]-g['rect'][3])/g['actual_corner_z_max']-1
        for k in [3,4,5,7,9,10]:
            if newarg<k:hist[str(k)]+=1;break
        else:hist['>=10']+=1
    if not g['necessary_D7_gate_pass']:
        (blocked_leaves if ref<0 else blocked_nodes).append(ref)
        continue
    rec['method1']=method1(rec,g);rec['method2']=method2(rec,g)
    opts=[(rec[n]['q80_bound'],0 if n=='method1' else 1,n) for n in ['method1','method2'] if rec[n]]
    rec['selected_method']=min(opts)[2] if opts else None
    rec['source_ids']=ids[rec['dfs_start']:rec['dfs_end']]
    survivors.append(rec)
assert len([r for r in remaining if r>=0])==11285
assert len(blocked_nodes)==11280 and len(blocked_leaves)==11277
assert len([r for r in survivors if r['ref']>=0])==5
assert len([r for r in survivors if r['ref']<0])==13

# Exact small antichain DP: choose full original nodes or their disjoint children.
# Keep the cheapest (then fewest blocks) option per covered-ID count; at most13
# point-gate-coverable remaining original leaves exist, so this is bounded.
def merge(left,right):
    out={}
    for n,(d,bs) in left.items():
        for m,(e,cs) in right.items():
            item=(d+e,bs+cs);old=out.get(n+m)
            if old is None or (item[0],len(item[1]))<(old[0],len(old[1])):out[n+m]=item
    return out


def dp(ref):
    rec=records[ref]
    if rec['dfs_end']<=18:return {0:(0,[])}
    if ref<0:out={0:(0,[])}
    else:
        _,_,l,r=tree['nodes'][ref];out=merge(dp(l),dp(r))
    method=rec.get('selected_method')
    if method:
        c=rec[method];item=(c['replacement_delta'],[ref]);old=out.get(rec['count'])
        if old is None or (item[0],len(item[1]))<(old[0],len(old[1])):out[rec['count']]=item
    return out


frontier=dp(tree['root'])
ok=[(count,delta,refs) for count,(delta,refs) in frontier.items() if F(delta)<budget_q80]
count,delta,refs=max(ok,key=lambda t:(t[0],-t[1],-len(t[2])))
covered=[]
for ref in refs:
    rec=records[ref];covered+=ids[rec['dfs_start']:rec['dfs_end']]
assert len(covered)==len(set(covered))==count and not set(covered)&set(ids[:18])
selected_sum=sum(records[ref][records[ref]['selected_method']]['q80_bound'] for ref in refs)
original_sum=sum(int(trial['leaves'][i][4]) for i in covered)
assert selected_sum-original_sum==delta
frontier_records=[{'unique_ids':c,'delta':d,'node_refs':rs,'budget_sufficient':F(d)<budget_q80}
                  for c,(d,rs) in sorted(frontier.items())]

# Largest feasible single original subtree, independently of the DP's lower-cost split.
eligible_blocks=[r for r in survivors if r['ref']>=0 and r['selected_method'] and r[r['selected_method']]['budget_sufficient']]
largest=max(eligible_blocks,key=lambda r:(r['count'],-r[r['selected_method']]['q80_bound'])) if eligible_blocks else None
# Original suffix frontier has only a few parent blocks; it is structural coverage,
# not numerical acceptance. Keep it to expose where the bulk method must change.
suffix=[]
def suffix_walk(ref):
    rec=records[ref]
    if rec['dfs_end']<=18:return
    if rec['dfs_start']>=18:suffix.append(ref);return
    _,_,l,r=tree['nodes'][ref];suffix_walk(l);suffix_walk(r)
suffix_walk(tree['root'])
assert sum(records[r]['count'] for r in suffix)==11290

named_refs=[257,443,540,698,229]
named=[]
for ref in named_refs:
    rr=records[ref]
    gg=rr.get('geometry',geometry(rr))
    named.append({k:rr[k] for k in ['ref','dfs_start','dfs_end','count','raw_bounds','normalized_bounds','path']}|
                 {'fully_in_remaining':rr['dfs_start']>=18,'geometry':gg,
                  'original_candidate_sum':prefix[rr['dfs_end']]-prefix[rr['dfs_start']]})
frontier_path=Path('/workspace/scratch/523c12d0c02e/a_round12/COST_FRONTIER.md')
frontier_bytes=frontier_path.read_bytes()

report={
 'status':'EXACT_FROZEN_DOMAIN_METHOD_SCREEN_NOT_LEAN_ACCEPTANCE',
 'scope':'Authorized F031 mainline A verification-method optimization; no scope expansion outside the frozen actual compact integral.',
 'baseline_commit':HEAD,'accepted_prefix_count':18,'accepted_prefix_bound':accepted,
 'remaining_actual_integrals':11290,'accepted_source_ids':ids[:18],
 'inputs':{'archive':pin(ap,ar,git_commit=ARCHIVE_COMMIT),'trial2':pin('trial2.json',tb),
           'producer':pin('certify_compact_2d.py',pb),'tree':pin(tp,trb,git_commit=HEAD),
           'validation':pin(BASE+'VALIDATION.json',vraw,git_commit=HEAD),
           'imports':pin(BASE+'IMPORT_IDENTITY.json',iraw,git_commit=HEAD),
           'checkpoint':pin(BASE+'CHECKPOINT.json',craw,git_commit=HEAD),
           'prior_screen':pin(BASE+'ROW15_REUSE_SCREEN.json',sraw,git_commit=HEAD),
           'valid_cost_frontier':pin(str(frontier_path),frontier_bytes)},
 'proof_boundary':{'actual_coefficient':4,'actual_region':'compactRegion intersect the original node box; actual closed-cut partition identity required',
     'enlargement':'Only the nonnegative majorant is integrated on the full box. Original C/order/cube/cutoffs stay intact.',
     'old_actual_integral_bounds_transferred_to_new_domains':False,
     'all_normalized_source_leaves_match_frozen_trial2':True,'all_accepted18_ids_excluded':True,
     'source_tree_total_unique_ids':11308,'new_XY_grid':False,'new_Lean_acceptance':False,
     'F031':'OPEN','F037':'OPEN','new_original_F_or_S1_closures':0},
 'supplier_pins':supplier_pins,
 'scalar_method':{'old_log_ratio':ratio0,'old_inner_scalar':I0,'old_outer':N0,
     'log_rule':'Exact rational r <= (1617/1024)^n, then log r <= n*log(1617/1024). No new log-value table.',
     'integral_rule':'I_block <=4*nx*ny*L0^2*weighted/Q <=m*(2*L0^2*I0/Q) <=m*N0/Q.',
     'fixed_scalar_check':'2*nx*ny*weighted <=m*I0; m is selected off-line and the fixed inequality must be checked in Lean.',
     'no_new_gap_log_innerceil_outerceil_table':True,
     'D10_uses_already_accepted_exact_q112_bound':True},
 'method_families':[
   {'id':1,'name':'Single existing endpoint on a complete original subtree','full_domain_geometric_screen':True,
    'all_complete_remaining_internal_nodes':11285,'necessary_gate_survivors':5,
    'description':'Use a checked source base/tent/above plane, one existing D10/D95/D9/D7, old log/outer scalar and one parent integral identity.'},
   {'id':2,'name':'Existing endpoints over unchanged producer slab/plane rule on an original subtree','full_domain_geometric_screen':True,
    'necessary_gate_obstruction_is_shared':True,
    'description':'Apply the frozen pure producer geometry rule to the same parent bounds, choose available points per slab and aggregate. A positive-volume old<7 region cannot be dropped.'},
   {'id':3,'name':'Small disjoint antichain of endpoint-covered original nodes','full_domain_geometric_screen':True,
    'absolute_original_leaf_count_limit_from_gate':13,
    'description':'Exact bounded antichain DP combines only complete original nodes lying in drop18 and includes all prior replacement costs.'}],
 'necessary_obstacle':{'cap_upper':'theta=299/500','smallest_available_point':7,
     'criterion':'(theta-x1-y1)/zmax-1 <7 implies an actual-domain point with old<=new<7, independently of the cap plane.',
     'witness_rule':'zphys=min(y1,(theta-x1-y1)/3); zthreshold=(theta-x1-y1)/8; z=(zthreshold+zphys)/2; x=x1,y=y1.',
     'verified_witness_conditions':'z0<z<zmax; z<=y<=x; x+y+3z<theta; 2<new=(theta-x-y-z)/z<7.',
     'blocked_remaining_internal_nodes':len(blocked_nodes),'blocked_remaining_leaves':len(blocked_leaves),
     'remaining_ideal_gate_surviving_leaves':13,
     'scope':'Rules out the full-domain use of these endpoint-gated families. It is not an impossibility result for paired/primitive or sharper analytic methods.',
     'actual_new_argument_corner_histogram_upper_bins':hist},
 'surviving_exact_node_screens':sorted(survivors,key=lambda r:(r['dfs_start'],-r['count'])),
 'largest_feasible_single_original_subtree':largest,
 'best_budget_feasible_antichain':{'unique_source_ids':covered,'unique_id_count':count,'node_refs':refs,
      'node_count':len(refs),'selected_q80_sum':selected_sum,'original_candidate_sum':original_sum,
      'replacement_delta':delta,'conditional_whole':whole+delta,'conditional_margin':margin-F(delta,Q),
      'remaining_after_hypothetical_acceptance':11290-count,
      'scope':'Maximum count in this bounded endpoint-family screen; cost is candidate comparison only, no compilation-time or mathematical global optimality claim.'},
 'antichain_frontier':frontier_records,
 'structural_drop18_suffix_antichain':[{'ref':r,'dfs_start':records[r]['dfs_start'],'dfs_end':records[r]['dfs_end'],
       'count':records[r]['count'],'bounds':records[r]['normalized_bounds']} for r in suffix],
 'named_block_obstacles':named,
 'budget':{'original_whole':prefix[-1],'original_prefix18':prefix[18],'accepted_prefix18':accepted,
     'accumulated_delta':accepted-prefix[18],'current_whole':whole,'current_margin':margin,
     'remaining_strict_extra_charge_q80':budget_q80,'max_integer_extra_charge':ceil(budget_q80)-1,
     'other_original_candidate_charges_and_G1to4_remain_conditional':True},
 'primitive_followup_constraint':{'fine_table_already_loaded_or_saved_at_endpoint_screen_time':False,
     'archive_members':archive_members,'fine_table_rebuilt':False,
     'HybridCross2048_accepted18_exact_sum':None,'HybridLocal512_accepted18_exact_sum':None,
     'HybridLocal256_accepted18_exact_sum':None,'ref443_HybridCross_or_Local_exact_charge':None,
     'reason':'Saved whole-domain totals/scripts and original fine leaf charges do not determine coarse/local accepted18 or ref443 charges. This endpoint screen does not construct the fine table.',
     'subsequent_authorized_followup':'Root separately authorized one pinned-source Python fine-table construction, shared by cross2048/local512/local256 on exactly18 accepted IDs plus ref443187 original leaves and its parent. No Lean recurrence or whole-partition production is authorized by that followup.',
     'bounded_followup_script':'bounded_hybrid_screen.py',
     'bounded_followup_input':'HYBRID_INPUTS.json',
     'bounded_followup_input_sha256':'cdd6f078244abcd66f00da93df0f7347ddd881426c2ac33b1b5dcde72b493f84',
     'forbidden_substitution':'Original fine accepted18 charges cannot replace unknown Hybrid accepted18 charges.'},
 'pilot_recommendation':{'primary':'Use an existing named original block (for example ref443,187 IDs) for a bounded paired/primitive reader/query-to-actual-integral pilot once its genuine numerical block input is available.',
     'endpoint_template_only':'Ref234 is the largest endpoint-covered original subtree (6 IDs); useful only as a small parent-integral/DFS-block template if that isolated structural risk needs a pilot.',
     'no_next_single_leaf_default':True,
     'stop_condition':'Do not turn the6-ID template into a leaf-by-leaf mainline; endpoint families leave at least11277 remaining original leaves outside their full-region gate.'},
 'limits':{'new_tables':0,'full_production_runs':0,'Lean_compiles':0,'queue_jobs':0,'repository_writes':0,
     'publication_attempts':0,'publication_block_preserved':True,'new_point_certificates':0}}
O.mkdir(parents=True,exist_ok=True)
(O/'BULK_METHOD_SCREEN.json').write_text(json.dumps(report,ensure_ascii=False,indent=2,default=encode)+'\n')
print(json.dumps({'status':report['status'],'necessary_gate_surviving_internal_nodes':5,'necessary_gate_surviving_leaves':13,
 'largest_subtree':largest,'best_antichain':report['best_budget_feasible_antichain'],
 'ref443':next(x for x in named if x['ref']==443),'budget':report['budget']},default=encode,ensure_ascii=False,indent=2))
