from pathlib import Path
import json,hashlib,struct,time,gzip,itertools
from fractions import Fraction as F
import certify_compact_2d as a
p=Path.cwd();data=json.loads((p/'trial2.json').read_text())
assert data['source_sha256']==hashlib.sha256((p/'certify_compact_2d.py').read_bytes()).hexdigest()
assert data['target_met'] and data['partition_complete']
leaves={tuple(x[:4]):(int(x[4]),x[5]) for x in data['leaves']}
assert len(leaves)==len(data['leaves'])==11308
Q=a.Q
assert sum(u for u,_ in leaves.values())==int(data['upper_numerator'])
seen=set();internal=0;max_depth=0
# Independent tree reconstruction. No priority or historical leaf IDs are trusted.
def cover(c,depth):
 global internal,max_depth
 if c in leaves:
  assert c not in seen
  seen.add(c);max_depth=max(max_depth,depth);return
 internal+=1
 assert internal<=len(leaves),('missing partition leaf',c)
 x0,x1,y0,y1=c
 if (x0,x1)==(y0,y1):
  m=(x0+x1)//2
  cc=[(x0,m,x0,m),(m,x1,x0,m),(m,x1,m,x1)]
 elif (x1-x0)*y0 >= (y1-y0)*x0:
  m=(x0+x1)//2;cc=[(x0,m,y0,y1),(m,x1,y0,y1)]
 else:
  m=(y0+y1)//2;cc=[(x0,x1,y0,m),(x0,x1,m,y1)]
 for t in cc:
  assert t[0]<t[1] and t[2]<t[3]
  cover(t,depth+1)
cuts=[a.orig.NK,a.orig.NMU,a.orig.NRHO]
for i in range(2):
 for j in range(i+1):cover((cuts[i],cuts[i+1],cuts[j],cuts[j+1]),0)
assert seen==set(leaves)
start=time.monotonic()
P=a.Primitive()
# Match the actual original delayed-function table stream, not just source hash.
h=hashlib.sha256()
for row in zip(P.t.ll,P.t.lh,P.t.hl,P.t.hh):
 h.update(b''.join(v.to_bytes(16,'little',signed=True) for v in row))
assert h.hexdigest()=='245dee4456df8eb7661ddba899473e251ad73aab9d22bd0d8bebdf2cc7af5fdb'
print('ORIGINAL TABLE IDENTITY PASS',h.hexdigest(),flush=True)
# Validate the primitive table independently from exact endpoints.
for i in range(2*P.n,P.end):
 a0=P.t.ll[i]*P.n//i
 a1=P.t.ll[i+1]*P.n//(i+1)
 b=P.t.point(2*i+1,2*P.n)[1]
 assert P.lo[i+1]-P.lo[i]==(a0+a1)//(2*P.n)
 assert P.hi[i+1]-P.hi[i]==-(-b//P.n)
 assert P.lo[i]<=P.hi[i]
assert 0<=P.lo[-1]<=P.hi[-1] and P.tail_lo<=P.tail_hi
checked_planes=0;checked_pieces=0;upper=0;worst_piece_count=0
for k,(c,(u,n)) in enumerate(sorted(leaves.items()),1):
 x0,x1,y0,y1=(F(t,a.DEN) for t in c)
 assert a.delta<=y0<y1<=a.rho and a.delta<=x0<x1<=a.rho
 diag=(x0==y0 and x1==y1)
 assert diag or y1<=x0
 assert x1<=a.mu or x0>=a.mu
 Z=min(y1,(a.theta-x0-y0)/3)
 if Z>a.delta:
  zz=a.delta
  for l,r,plane in a.pieces(x0,x1,y0,y1,a.delta,Z,diag):
   assert l==zz and l<r<=Z;zz=r
   aa,b,cc,d=plane
   assert b<=1 and cc<=1
   vertices=list(itertools.product((x0,x1),(y0,y1),(l,r)))
   values=[aa+b*x+cc*y+d*z for x,y,z in vertices]
   assert max(values)<=a.theta
   if x0>=a.mu:
    if diag:assert b==cc==d==0 and aa<=a.v(x1)
    else:assert all(v<=a.v(x) for v,(x,y,z) in zip(values,vertices))
   else:
    # An independent, direct vertex test: there must be ONE original
    # cap branch above this affine minorant at every corner. Each original
    # v-branch is concave (minimum of two affine functions), so the
    # inequality holds throughout the rectangle, not just at its corners.
    ok=any(all(vv<=a.v(j*x+m*y+n*z) for vv,(x,y,z) in zip(values,vertices)) for j,m,n in a.BRANCHES)
    ok=ok or all(vv<=F(153,256)-F(3,8)*z for vv,(x,y,z) in zip(values,vertices))
    assert ok,('minorant',c,l,r,plane)
   checked_planes+=1
  assert zz==Z
 else: assert u==n==0
 val,parts=a.box(P,c);assert (val,parts)==(u,n),(c,u,n,val,parts)
 checked_pieces+=parts;upper+=val;worst_piece_count=max(worst_piece_count,parts)
 if k%2000==0:print('REPLAY',k,'CAP_PIECES',checked_planes,'SECONDS',round(time.monotonic()-start,3),flush=True)
assert checked_pieces==data['inner_piece_count_final'] and upper==int(data['upper_numerator'])
assert F(upper,Q)<F(11947,100000)
# Distinct primitive input queries in the retained replay, not an estimate of Lean steps.
queries=P.p.cache_info()
point=P.point.cache_info()
summary={'status':'RATIONAL_REPLAY_AND_GEOMETRY_CHECK_PASS_NOT_LEAN_CERTIFICATE','source_sha256':data['source_sha256'],'candidate_sha256':hashlib.sha256((p/'trial2.json').read_bytes()).hexdigest(),'original_sieve_table_sha256':h.hexdigest(),'complete_outer_partition':True,'leaves_replayed':len(seen),'partition_internal_nodes':internal,'partition_max_depth':max_depth,'affine_cap_pieces_vertex_checked':checked_planes,'inner_pieces_replayed':checked_pieces,'max_inner_pieces_per_outer_leaf':worst_piece_count,'primitive_table_intervals':10*P.n,'primitive_queries':queries._asdict(),'point_queries':point._asdict(),'upper_numerator':str(upper),'upper_denominator':str(Q),'strict_target_met':True,'replay_seconds':time.monotonic()-start,'analytic_assumptions':'Frozen compact integral and reduced cap dictionary, fbar monotone and concave on [2,infty), zero extension below 2, original SieveTable point enclosures and tail monotonicity. Formal proof of new primitive, Fubini/substitution, symmetry and geometric/arithmetic verification still required.'}
(p/'REPLAY.json').write_text(json.dumps(summary,indent=2)+'\n')
print('REPLAY_RESULT',json.dumps(summary),flush=True)
