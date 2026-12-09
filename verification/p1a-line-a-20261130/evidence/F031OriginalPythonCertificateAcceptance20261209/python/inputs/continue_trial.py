from pathlib import Path
import sys,json,time,hashlib,heapq
from fractions import Fraction as F
from certify_compact_2d import *
p=Path.cwd();old=json.loads((p/'trial1.json').read_text())
assert old['source_sha256']==hashlib.sha256((p/'certify_compact_2d.py').read_bytes()).hexdigest()
assert old['status']=='EXACT_RATIONAL_NUMERICAL_CANDIDATE_NOT_LEAN_VERIFIED'
leaves={tuple(x[:4]):(int(x[4]),x[5]) for x in old['leaves']}
assert len(leaves)==len(old['leaves'])==10000
total=sum(u for u,_ in leaves.values());assert total==int(old['upper_numerator'])
heap=[];seq=0;ev=0;parts=0;splits=0;history=[];start=time.monotonic();P=Primitive()
def push(c,u):
 global seq
 if u>0:
  score=u*max((c[1]-c[0])/c[0],(c[3]-c[2])/c[2])
  seq+=1;heapq.heappush(heap,(-score,seq,c))
for c,(u,k) in leaves.items():push(c,u)
def report():
 row={'additional_splits':splits,'additional_evaluations':ev,'leaf_boxes':len(leaves),'upper_Q80':str(total),'upper_display':float(F(total,Q)),'elapsed_seconds':round(time.monotonic()-start,3)}
 history.append(row);print(json.dumps(row),flush=True)
report()
while F(total,Q)>TARGET and len(leaves)<20000 and time.monotonic()-start<65 and heap:
 _,_,c=heapq.heappop(heap);u,k=leaves.pop(c);total-=u
 for cc in children(c):
  v,q=box(P,cc);ev+=1;parts+=q;total+=v;leaves[cc]=(v,q);push(cc,v)
 splits+=1
 if splits%250==0:report()
report()
assert sum(u for u,_ in leaves.values())==total
# Check the complete final adaptive partition by recursively reconstructing
# the original three roots with the exact deterministic children rule.
seen=set();internal=0
def cover(c):
 global internal
 if c in leaves:
  assert c not in seen;seen.add(c);return
 internal+=1
 assert internal<=len(leaves),('partition missing leaf',c)
 for cc in children(c):cover(cc)
cuts=[orig.NK,orig.NMU,orig.NRHO]
for i in range(2):
 for j in range(i+1):cover((cuts[i],cuts[i+1],cuts[j],cuts[j+1]))
assert seen==set(leaves)
# Independently confirm target budget in original frozen rational constants.
gains=[F(10601625247768616959055,2**78),F(3037921066812732539869,2**78),F(1648717268323516459667,2**80),F(145496122603609407505,2**77)]
base=F(2000,299)+F(7179974843999672947,2**73)+F(319683857488126290909150567,2**111)
u=F(145007961227048312210593427530128000784681,11807308407697609823574244952794825721118720000)
K=F(3380883,500000)
upper=F(total,Q);budget=base+upper-sum(gains)+2*u
result={'status':'EXACT_RATIONAL_NUMERICAL_CANDIDATE_NOT_LEAN_VERIFIED','target':str(TARGET),'target_met':upper<=TARGET,'upper_numerator':str(total),'upper_denominator':str(Q),'upper_exact':str(upper),'upper_display':float(upper),'strict_margin':str(TARGET-upper),'leaf_boxes':len(leaves),'partition_complete':True,'partition_internal_nodes':internal,'inner_piece_count_final':sum(k for _,k in leaves.values()),'evaluations_total':old['evaluations']+ev,'time_seconds_total':old['time_seconds']+time.monotonic()-start,'source_sha256':old['source_sha256'],'parent_trial_sha256':hashlib.sha256((p/'trial1.json').read_bytes()).hexdigest(),'conditional_G1to4_budget_exact':str(budget),'conditional_G1to4_budget_display':float(budget),'conditional_G1to4_margin_exact':str(K-budget),'conditional_G1to4_margin_display':float(K-budget),'history':old['history']+history,'leaves':[[*c,str(u),k] for c,(u,k) in sorted(leaves.items())]}
(p/'trial2.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
print('RESULT',json.dumps({k:v for k,v in result.items() if k not in ['leaves','history']}),flush=True)
