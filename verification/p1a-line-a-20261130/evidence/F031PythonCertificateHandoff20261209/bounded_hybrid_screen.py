#!/usr/bin/env python3
"""Bounded F031 numerical screen using one pinned historical Python point table.

Usage: python3 bounded_hybrid_screen.py HYBRID_INPUTS.json OUTPUT_DIRECTORY

Only cross2048/local512/local256 are evaluated, on the accepted18 original
IDs, original ref443's187 IDs, and that parent box. Local256 also evaluates
two fringe-only variants on those187 existing leaves and a16-cell pilot.
No whole-partition numerical loop, Lean, remote queue or publication exists.
"""
import sys
sys.dont_write_bytecode = True
import ast
import copy
import hashlib
import json
import time
from fractions import Fraction as F
from pathlib import Path

assert len(sys.argv)==3, 'python3 bounded_hybrid_screen.py HYBRID_INPUTS.json OUTPUT_DIRECTORY'
input_path=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
input_raw=input_path.read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(input_raw)=='cdd6f078244abcd66f00da93df0f7347ddd881426c2ac33b1b5dcde72b493f84'
inputs=json.loads(input_raw)
source_checks=[]
for path,want in inputs['source_pins'].items():
    raw=Path(path).read_bytes()
    assert sha(raw)==want,path
    source_checks.append({'path':path,'bytes':len(raw),'sha256':want})

sys.path.insert(0,'/workspace/f031-grid-reassessment-20261207')
import hybrid_screen as hybrid
import hybrid_cross_screen as cross
c=hybrid.c
assert cross.c is c and hybrid.FINE==16384
assert c.Q==2**80 and c.DEN==805306368000
assert F(c.theta)==F(299,500) and F(c.mu)==F(25,128) and F(c.delta)==F(1,100)
trial_path=hybrid.old.orig.p/'trial2.json'
trial_raw=trial_path.read_bytes()
assert sha(trial_raw)==inputs['source_trial2_sha256']
trial=json.loads(trial_raw)
assert trial['partition_complete'] and trial['leaf_boxes']==len(trial['leaves'])==11308
accepted_ids=inputs['accepted18_ids'];target_ids=inputs['target_ids']
assert len(accepted_ids)==len(set(accepted_ids))==18
assert len(target_ids)==len(set(target_ids))==187 and not set(target_ids)&set(accepted_ids)
selected=[[i,trial['leaves'][i]] for i in accepted_ids+target_ids]
assert len(selected)==inputs['selected_row_count']==205
assert selected==inputs['selected_rows']
assert sha(json.dumps(selected,separators=(',',':')).encode())==inputs['selected_rows_sha256']
assert all(trial['leaves'][i][3]<trial['leaves'][i][0] for i in target_ids)
parent=tuple(inputs['target_node']['normalized_bounds'])
assert parent==(82669731840,119978065920,45361397760,64015564800)
assert parent[3]<parent[0]
assert sum(int(trial['leaves'][i][4]) for i in accepted_ids)==inputs['fine_prefix18_sum']
assert sum(int(trial['leaves'][i][4]) for i in target_ids)==inputs['fine_target_sum']
Q=c.Q;accepted=inputs['accepted_prefix18_bound'];cap=F(inputs['current_conditional_cap'])
fine_whole=inputs['fine_whole'];fine_target=inputs['fine_target_sum']
current_whole=inputs['current_fine_remainder_whole']
assert current_whole==fine_whole+accepted-inputs['fine_prefix18_sum']
assert cap==F(trial['conditional_G1to4_margin_exact'])+F(fine_whole,Q)

def amount(n):
    m=cap-F(n,Q)
    return {'whole_q80':n,'conditional_margin_exact':str(m),'conditional_margin_decimal':float(m),
            'strict_conditional_pass':m>0}

def eval_rows(P,ids,box):
    result=[]
    for sid in ids:
        cell=trial['leaves'][sid]
        value,pieces=box(P,tuple(cell[:4]))
        assert isinstance(value,int) and value>=0 and pieces==cell[5],sid
        result.append({'source_id':sid,'bounds':cell[:4],'q80':value,'piece_count':pieces})
    return result

def total(rows):return sum(r['q80'] for r in rows)
def count_parts(rows):return sum(r['piece_count'] for r in rows)

# Alter only two tests of the pinned original box body. Original XY boxes,
# zcore/hull cut list, source planes, log moments and coefficient stay intact.
box_ast=next(n for n in ast.parse(Path(c.__file__).read_bytes()).body
             if isinstance(n,ast.FunctionDef) and n.name=='box')

class ForceFringe(ast.NodeTransformer):
    def __init__(self,paired):self.paired=paired;self.core_edits=0;self.paired_edits=0
    def visit_If(self,node):
        self.generic_visit(node)
        t=node.test
        if (isinstance(t,ast.Compare) and isinstance(t.left,ast.Name) and t.left.id=='zH'
            and len(t.ops)==len(t.comparators)==1 and isinstance(t.comparators[0],ast.Name)
            and t.comparators[0].id=='zcore'):
            if isinstance(t.ops[0],ast.LtE):
                self.core_edits+=1;node.test=ast.Constant(False)
            elif isinstance(t.ops[0],ast.Gt):
                self.paired_edits+=1;node.test=ast.Constant(self.paired)
        return node

variants={};variant_sources={}
for label,paired in [('fringe_paired',True),('fringe_raw',False)]:
    transform=ForceFringe(paired)
    fn=transform.visit(copy.deepcopy(box_ast));fn.name='box_'+label
    assert transform.core_edits==transform.paired_edits==1
    mod=ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[]))
    generated=ast.unparse(mod)+'\n'
    namespace=vars(c).copy()
    exec(compile(mod,'<pinned box '+label+'>','exec'),namespace)
    variants[label]=namespace[fn.name]
    variant_sources[label]={'sha256':sha(generated.encode()),'source':generated,
                            'core_branch_forced_false':1,'paired_branch_forced':paired}

start=time.monotonic()
real_table_class=c.orig.SieveTable
fine_start=time.monotonic()
shared_table=real_table_class(hybrid.FINE,12)
fine_seconds=time.monotonic()-fine_start
fine_constructor_calls=1
borrow_calls=[]

def borrow_existing_fine(n,end):
    assert n==hybrid.FINE and end==12,(n,end)
    borrow_calls.append([n,end])
    return shared_table

# Existing pinned HybridPrimitive.__init__ is run unchanged. Its constructor
# request is served by this exact same already constructed table each time.
c.orig.SieveTable=borrow_existing_fine
results=[];pilot=None
try:
    for label,n,cls in [('cross2048',2048,cross.CrossPrimitive),
                        ('local512',512,hybrid.HybridPrimitive),
                        ('local256',256,hybrid.HybridPrimitive)]:
        t0=time.monotonic();P=cls(n);build_seconds=time.monotonic()-t0
        assert P.t is shared_table and P.n==n
        t1=time.monotonic()
        oldrows=eval_rows(P,accepted_ids,c.box)
        targetrows=eval_rows(P,target_ids,c.box)
        pcharge,ppieces=c.box(P,parent)
        assert isinstance(pcharge,int) and pcharge>=0
        C18,H443=total(oldrows),total(targetrows)
        saved=inputs['saved_method_whole_q80'][label]
        mixed=saved-C18+accepted
        assert C18>=0 and H443>=0
        result={'method':label,'point_grid':hybrid.FINE,'primitive_grid':n,
          'primitive_intervals':10*n,'shared_fine_table_identity':True,
          'primitive_build_seconds':round(build_seconds,6),
          'accepted18_rows':oldrows,'accepted18_C18':C18,'accepted18_piece_count':count_parts(oldrows),
          'ref443_rows':targetrows,'ref443_leaf_count':187,'ref443_sum_q80':H443,
          'ref443_piece_count':count_parts(targetrows),'ref443_parent_q80':pcharge,
          'ref443_parent_piece_count':ppieces,'parent_minus_187_sum_q80':pcharge-H443,
          'saved_whole_not_rerun':amount(saved),
          'mixed_actual_prefix18_saved_method_remainder':amount(mixed),
          'only_ref443_187_replaced_in_current_fine_remainder':amount(current_whole+H443-fine_target),
          'only_ref443_parent_replaced_in_current_fine_remainder':amount(current_whole+pcharge-fine_target),
          'parent_replaced_in_mixed_method_remainder':amount(mixed+pcharge-H443),
          'normal_evaluation_seconds':round(time.monotonic()-t1,6)}
        if label=='local256':
            var_start=time.monotonic();vrows={}
            for variant,box in variants.items():
                rr=eval_rows(P,target_ids,box);ss=total(rr);extra=ss-H443
                vrows[variant]={'rows':rr,'sum_q80':ss,'piece_count':count_parts(rr),
                   'extra_vs_normal187_q80':extra,
                   'saved_whole_with_only_this_block_variant':amount(saved+extra),
                   'mixed_actual_prefix18_with_only_this_block_variant':amount(mixed+extra),
                   'current_fine_remainder_with_only_this_block_variant':amount(current_whole+ss-fine_target),
                   'actual_coefficient':4,'all_rows_off_diagonal':True,'original_z_piece_count_preserved':True}
            assert all(r['q80']<=s['q80'] for r,s in zip(vrows['fringe_paired']['rows'],vrows['fringe_raw']['rows']))
            result['fringe_only_variants']=vrows
            result['fringe_variant_seconds']=round(time.monotonic()-var_start,6)
            # The requested first16coarse cells require only the already paid
            # historical fine-point range [32768,33792], not a new table.
            pairs={}
            for k in [0,8,16]:
                index=2*n+k
                pairs[str(k)]={'coarse_index':index,'point':str(F(index,n)),
                              'lo':P.lo[index],'hi':P.hi[index]}
            d8_16=[pairs['16']['lo']-pairs['8']['lo'],pairs['16']['hi']-pairs['8']['hi']]
            assert list(P.interval(F(2),F(65,32)))==[pairs['8']['lo'],pairs['8']['hi']]
            assert list(P.interval(F(2),F(33,16)))==[pairs['16']['lo'],pairs['16']['hi']]
            assert list(P.interval(F(65,32),F(33,16)))==d8_16
            steps=[]
            for k in range(16):
                i=2*n+k;l0=shared_table.point(i,n)[0];l1=shared_table.point(i+1,n)[0]
                mid=shared_table.point(2*i+1,2*n)[1]
                lo=(l0+l1)//(2*n);hi=c.cdiv(mid,n)
                assert P.lo[i+1]-P.lo[i]==lo and P.hi[i+1]-P.hi[i]==hi
                steps.append({'coarse_index':i,'lo_left':l0,'lo_right':l1,'hi_midpoint':mid,
                              'lo_increment':lo,'hi_increment':hi})
            pilot={'point_grid':16384,'primitive_grid':256,'coarse_cells':16,
              'fine_point_start':32768,'fine_point_end_inclusive':33792,
              'fine_dynamic_steps':1024,'physical_argument_interval':['2','33/16'],
              'prefix_pairs':pairs,'same_direction_difference_16_minus_8':d8_16,
              'steps':steps,'same_direction_difference_not_cross_subtraction':True,
              'eight_interval':['2','65/32'],'last_eight_interval':['65/32','33/16'],
              'new_point_table_constructed_for_pilot':False,'new_Lean_acceptance':False}
        results.append(result)
        print(json.dumps({'phase':'bounded_method_complete','method':label,'C18':C18,
             'ref443_sum_q80':H443,'parent_q80':pcharge,
             'mixed_margin':result['mixed_actual_prefix18_saved_method_remainder']['conditional_margin_exact'],
             'variants':{k:{'sum_q80':a['sum_q80'],'extra_q80':a['extra_vs_normal187_q80'],
               'mixed_margin':a['mixed_actual_prefix18_with_only_this_block_variant']['conditional_margin_exact']}
               for k,a in result.get('fringe_only_variants',{}).items()}},ensure_ascii=False),flush=True)
finally:
    c.orig.SieveTable=real_table_class

assert fine_constructor_calls==1 and borrow_calls==[[16384,12],[16384,12],[16384,12]]
assert [r['method'] for r in results]==inputs['method_order']
assert len({r['accepted18_piece_count'] for r in results})==1
assert len({r['ref443_piece_count'] for r in results})==1
report={'status':'BOUNDED_PINNED_PYTHON_NUMERICAL_SCREEN_NOT_LEAN_ACCEPTANCE',
 'baseline_commit':inputs['baseline_commit'],'date_asia_shanghai':'2026-12-09',
 'input_sha256':sha(input_raw),'input_bytes':len(input_raw),'source_pin_checks':source_checks,
 'trial2_sha256':sha(trial_raw),'selected_rows_sha256':inputs['selected_rows_sha256'],
 'source_tree_sha256':inputs['source_tree_sha256'],'source_grid_reassessment_sha256':inputs['source_grid_reassessment_sha256'],
 'target_node':inputs['target_node'],'accepted18_ids':accepted_ids,'target187_ids':target_ids,
 'accepted_prefix18_bound':accepted,'remaining_actual_integrals':11290,
 'current_conditional_cap':str(cap),'current_conditional_state':amount(current_whole),
 'saved_screen_cap_for_reference':str(hybrid.old.orig.caps[4]),
 'current_cap_minus_saved_screen_cap':str(cap-hybrid.old.orig.caps[4]),
 'fine_point_table_constructions':fine_constructor_calls,'shared_table_borrow_calls':borrow_calls,
 'fine_table_construction_seconds':round(fine_seconds,6),'fine_table_grid':16384,
 'fine_table_ll_length':len(shared_table.ll),'fine_table_hh_length':len(shared_table.hh),
 'results':results,'local256_representative_pilot':pilot,
 'variant_source_transformations':variant_sources,
 'scope':{'methods':3,'normal_original_leaf_evaluations_per_method':205,
          'parent_box_evaluations_per_method':1,'local256_extra_variant_leaf_evaluations':374,
          'total_original_leaf_or_parent_box_evaluations':992,
          'same_original187_leaf_partition':True,'new_XY_grid':False,
          'full_partition_numerical_reruns':0,'Lean_compiles':0,'queue_jobs_by_script':0,
          'new_point_certificate_or_Lean_recurrence':False,'publication_attempts':0,
          'F031':'OPEN','F037':'OPEN','actual_new_integrals_accepted':0},
 'limitations':['Saved whole totals are reused, not rerun; their unaccepted numerical-screen status persists.',
   'Current prefix18 is replaced by its actual accepted bound using each method own recomputed C18.',
   'The187-leaf sum, parent estimate, and forced fringe variants require actual reader/query/integral/partition/outer acceptance.',
   'Conditional budgets retain all original gain/error/full-density obligations. Python comparisons are not kernel proof.'],
 'wall_seconds':round(time.monotonic()-start,6)}
out.mkdir(parents=True,exist_ok=True)
output=out/'BOUNDED_HYBRID_SCREEN.json'
output.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'phase':'complete','status':report['status'],'path':str(output),
                  'bytes':output.stat().st_size,'sha256':sha(output.read_bytes()),
                  'wall_seconds':report['wall_seconds'],'fine_constructions':fine_constructor_calls,
                  'pilot':pilot},ensure_ascii=False),flush=True)
