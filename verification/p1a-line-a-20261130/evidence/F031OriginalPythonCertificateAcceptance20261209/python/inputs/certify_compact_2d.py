from pathlib import Path
import sys, json, hashlib, time, heapq, math
from fractions import Fraction as F
from functools import lru_cache
BASE=Path('/workspace/f031-slava-fallback-20261206')
SOURCE=BASE/'frozen-recovery-source'
assert hashlib.sha256((SOURCE/'certify_extended_prefix.py').read_bytes()).hexdigest()=='1b77aa5deb90e0f39e06c776847a7e9fff27e23d584036955741b015ca05ad29'
assert hashlib.sha256((SOURCE/'certify_conservative_chen.py').read_bytes()).hexdigest()=='67b9429667e18786058e0fe58676fbe09d556868468f1281166cac2b55f8604e'
sys.path.insert(0,str(SOURCE))
import certify_extended_prefix as orig
Q=orig.Q; DEN=orig.DEN
theta,mu,rho,delta=orig.THETA,orig.MU,orig.RHO,orig.TAIL_CUTOFF
TARGET=F(11947,100000)
def fl(x):return x.numerator//x.denominator
def ce(x):return -((-x.numerator)//x.denominator)
def cdiv(a,b):return -(-a//b)
# Fbar/fbar enclosure from the unchanged historical table. Cumulative
# antiderivative enclosures use the proven concavity of fbar on [2,infty):
# trapezoid <= integral <= midpoint. The function is zero for s<=2.
class Primitive:
 def __init__(self,n=16384):
  self.t=orig.SieveTable(n,12); self.n=n; self.end=12*n
  self.lo=[0]*(self.end+1); self.hi=[0]*(self.end+1)
  for i in range(2*n,self.end):
   l0=self.t.ll[i]*n//i;l1=self.t.ll[i+1]*n//(i+1)
   # midpoint fbar upper with original interpolation remainder
   a,b=2*i+1,2*n
   h=self.t.point(a,b)[1]
   self.lo[i+1]=self.lo[i]+(l0+l1)//(2*n)
   self.hi[i+1]=self.hi[i]+cdiv(h,n)
  self.tail_lo=self.t.ll[self.end]//12
  self.tail_hi=cdiv(self.t.hh[self.end],12)
 @lru_cache(maxsize=300000)
 def point(self,s):
  return self.t.point(s.numerator,s.denominator)
 @lru_cache(maxsize=300000)
 def p(self,s):
  if s<=2:return 0,0
  if s>=12:
   d=s-12
   return self.lo[-1]+fl(d*self.tail_lo),self.hi[-1]+ce(d*self.tail_hi)
  i=fl(s*self.n);a=F(i,self.n);h=s-a
  if h==0:return self.lo[i],self.hi[i]
  lo=self.point(a)[0];lo2=self.point(s)[0]
  hi=self.point((a+s)/2)[1]
  return self.lo[i]+fl(h*(lo+lo2)/2),self.hi[i]+ce(h*hi)
 def integral(self,A,C,l,h):
  assert l<=h
  if l==h:return 0,0
  if A==0:
   u,v=self.point(C)
   return fl((h-l)*u),ce((h-l)*v)
  s,t=A*l+C,A*h+C
  if A<0:s,t=t,s;A=-A
  if t<=2:return 0,0
  a,b=self.p(s),self.p(t)
  return max(0,fl(F(b[0]-a[1],1)/A)),max(0,ce(F(b[1]-a[0],1)/A))

def v(t):return min((1+t)/2,F(57,64)-F(3,2)*t)
def cap_affine(b,c,d,x0,x1,y0,y1,z0,z1):
 # Exact line on one tent branch, otherwise the chord on the full
 # possible argument interval. Concavity proves the chord minorant.
 low=b*x0+c*y0+d*z0;high=b*x1+c*y1+d*z1
 if high<=mu:a,k=F(1,2),F(1,2)
 elif low>=mu:a,k=F(57,64),-F(3,2)
 else:
  k=(v(high)-v(low))/(high-low);a=v(low)-k*low
 return a,k*b,k*c,k*d
BRANCHES=((1,0,0),(0,1,0),(1,1,0),(1,0,1),(0,1,1),(1,1,1))
def max_hull(planes, xm,ym,z0,z1):
 # Select any valid affine minorant; choosing the largest at the
 # midpoint x,y for each z gives an efficient piecewise minorant.
 lines={}
 for p in planes:
  a,b,c,d=p;A=a+b*xm+c*ym
  if d not in lines or A>lines[d][0]:lines[d]=(A,p)
 hull=[] # (intercept, slope, plane, first active z)
 for d,(a,p) in sorted(lines.items()):
  t=None
  while hull:
   ap,dp,pp,tp=hull[-1]
   t=(ap-a)/(d-dp)
   if tp is None or t>tp:break
   hull.pop()
  if not hull:t=None
  hull.append((a,d,p,t))
 for i,(_,_,p,t) in enumerate(hull):
  l=max(z0,t) if t is not None else z0
  r=min(z1,hull[i+1][3]) if i+1<len(hull) else z1
  if l<r:yield l,r,p
def pieces(x0,x1,y0,y1,z0,z1,diag):
 if x0>=mu:
  # above mu the symmetric extension uses v(max(x,y)); on a diagonal
  # square use the constant v(x1), otherwise x is the leading variable.
  p=(v(x1),F(0),F(0),F(0)) if diag else (F(57,64),-F(3,2),F(0),F(0))
  yield z0,z1,p;return
 assert x1<=mu
 cuts={z0,z1}
 for b,c,d in BRANCHES:
  if d:
   for t in (mu-b*x0-c*y0,mu-b*x1-c*y1):
    if z0<t<z1:cuts.add(t)
 cuts=sorted(cuts);xm=(x0+x1)/2;ym=(y0+y1)/2
 for l,h in zip(cuts,cuts[1:]):
  planes=[cap_affine(b,c,d,x0,x1,y0,y1,l,h) for b,c,d in BRANCHES]
  planes.append((F(153,256),F(0),F(0),-F(3,8)))
  yield from max_hull(planes,xm,ym,l,h)

@lru_cache(maxsize=200000)
def log_moments(a,b):
 lo,hi=orig.logarithmic_width(a,b)
 assert 0<lo<=hi
 # E[x] under dx/x, x in normalized coordinates.
 return lo,hi,F((b-a)*Q,DEN*hi),F((b-a)*Q,DEN*lo)

def rpieces(l,h,A,C):
 if A!=0:
  c=(2-C)/A
  if l<c<h:return ((l,c),(c,h))
 return ((l,h),)
def paired_upper(P,l,h,A,C,B,D):
 # old s >= A*r+C, increment <= B*r+D >=0. For increasing
 # zero-extended fbar concave above 2 the max increment is at
 # max(2, lower old argument). Integrate that pointwise upper.
 ans=0
 for u,vv in rpieces(l,h,A,C):
  a,c=(A,C) if A*(u+vv)/2+C>=2 else (F(0),F(2))
  nh=P.integral(a+B,c+D,u,vv)[1]
  ol=P.integral(a,c,u,vv)[0]
  ans+=max(0,nh-ol)
 return ans
def box(P,cell):
 X0,X1,Y0,Y1=cell
 diag=(X0==Y0 and X1==Y1)
 assert diag or Y1<=X0
 x0,x1,y0,y1=(F(t,DEN) for t in cell)
 zmax=min(y1,(theta-x0-y0)/3)
 if zmax<=delta:return 0,0
 zcore=min(y0,(theta-x1-y1)/3,zmax)
 lx,Lx,exl,exh=log_moments(X0,X1)
 ly,Ly,eyl,eyh=log_moments(Y0,Y1)
 upper=0;parts=0
 for zl,zh,(a,b,c,d) in pieces(x0,x1,y0,y1,delta,zmax,diag):
  assert b<=1 and c<=1
  # Since b,c<=1, affine old arguments at extreme x,y give interval.
  A0=a+(b-1)*x1+(c-1)*y1
  A1=a+(b-1)*x0+(c-1)*y0
  C=d-1
  Am=a+(b-1)*exh+(c-1)*eyh
  if A1>A0:
   w=min(F(1),max(F(0),(Am-A0)/(A1-A0)))
  else:w=F(0)
  # For all points, lambda_affine<=actual cap<=theta.
  cap_min=a+b*(x0 if b>=0 else x1)+c*(y0 if c>=0 else y1)
  B=theta-cap_min;D=-d
  # Cap minorant is below theta over complete rectangular interval.
  cap_max=a+b*(x1 if b>=0 else x0)+c*(y1 if c>=0 else y0)
  assert cap_max+max(d*zl,d*zh)<=theta
  zs=[zl,zh] if not zl<zcore<zh else [zl,zcore,zh]
  for zL,zH in zip(zs,zs[1:]):
   l,h=1/zH,1/zL
   # Compare two directed estimates; both enlarge only nonnegative
   # integrand. On core, Jensen in x,y and chord for old argument
   # preserve the first-order correlation.
   if zH<=zcore:
    n=P.integral(theta-exl-eyl,F(-1),l,h)[1]
    old=0
    for u,vv in rpieces(l,h,A0,C):
     l0=P.integral(A0,C,u,vv)[0]
     if A0*(u+vv)/2+C>=2 and A1>A0:
      l1=P.integral(A1,C,u,vv)[0]
      old+=fl((1-w)*l0+w*l1)
     else:old+=l0
    U=max(0,n-old)
   else:
    n=P.integral(theta-x0-y0,F(-1),l,h)[1]
    old=P.integral(A0,C,l,h)[0]
    U=max(0,n-old)
   # Pair estimate most valuable on fringe. For core Jensen usually
   # stronger; use paired only where old concavity cannot be applied.
   if zH>zcore:
    U=min(U,paired_upper(P,l,h,A0,C,B,D))
   upper+=U;parts+=1
 # dx/x dy/y weight; diagonal square contributes half by symmetry.
 return cdiv(upper*Lx*Ly*(2 if diag else 4),Q*Q),parts

def children(cell):
 x0,x1,y0,y1=cell
 if x0==y0 and x1==y1:
  m=(x0+x1)//2;assert x0<m<x1
  return [(x0,m,x0,m),(m,x1,x0,m),(m,x1,m,x1)]
 if (x1-x0)*y0 >= (y1-y0)*x0:
  m=(x0+x1)//2;assert x0<m<x1
  return [(x0,m,y0,y1),(m,x1,y0,y1)]
 m=(y0+y1)//2;assert y0<m<y1
 return [(x0,x1,y0,m),(x0,x1,m,y1)]

def main():
 import argparse
 ap=argparse.ArgumentParser()
 ap.add_argument('--max-boxes',type=int,default=30000)
 ap.add_argument('--seconds',type=int,default=90)
 ap.add_argument('--out',type=Path,required=True)
 args=ap.parse_args()
 start=time.monotonic();P=Primitive()
 print(json.dumps({'table_seconds':time.monotonic()-start,'primitive_at_12_width_Q80':str(P.hi[-1]-P.lo[-1]),'target':str(TARGET)}),flush=True)
 # All integer endpoints, frozen cuts, and exact ordered domain coverage.
 cuts=[orig.NK,orig.NMU,orig.NRHO]
 initial=[(cuts[i],cuts[i+1],cuts[j],cuts[j+1]) for i in range(2) for j in range(i+1)]
 heap=[];total=0;leaves={};seq=0;evals=0;parts=0;split_count=0;history=[]
 def add(c):
  nonlocal total,seq,evals,parts
  u,p=box(P,c);evals+=1;parts+=p;total+=u;leaves[c]=(u,p)
  if u>0:
   # priority only; floating values cannot affect the validity of any bound
   # or stopping condition. Area/cost weighting uses integer upper charge.
   score=u*max((c[1]-c[0])/c[0],(c[3]-c[2])/c[2])
   seq+=1;heapq.heappush(heap,(-score,seq,c))
 for c in initial:add(c)
 def report():
  row={'splits':split_count,'evaluations':evals,'leaves':len(leaves),'inner_pieces_evaluated':parts,'upper_Q80':str(total),'upper':float(F(total,Q)),'elapsed_seconds':round(time.monotonic()-start,3)}
  history.append(row);print(json.dumps(row),flush=True)
 report()
 while F(total,Q)>TARGET and len(leaves)<args.max_boxes and time.monotonic()-start<args.seconds and heap:
  _,_,c=heapq.heappop(heap)
  u,p=leaves.pop(c);total-=u
  for cc in children(c):add(cc)
  split_count+=1
  if split_count%250==0:report()
 report()
 assert sum(u for u,_ in leaves.values())==total
 result={'status':'EXACT_RATIONAL_NUMERICAL_CANDIDATE_NOT_LEAN_VERIFIED','target':str(TARGET),'target_met':F(total,Q)<=TARGET,'upper_numerator':str(total),'upper_denominator':str(Q),'upper_exact':str(F(total,Q)),'upper_display':float(F(total,Q)),'strict_margin':str(TARGET-F(total,Q)),'leaf_boxes':len(leaves),'evaluations':evals,'inner_piece_count_final':sum(p for _,p in leaves.values()),'inner_piece_evaluations':parts,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'time_seconds':time.monotonic()-start,'history':history,'leaves':[[*c,str(u),p] for c,(u,p) in sorted(leaves.items())]}
 args.out.write_text(json.dumps(result,separators=(',',':'))+'\n')
 print('RESULT',json.dumps({k:v for k,v in result.items() if k not in ['leaves','history']}),flush=True)
if __name__=='__main__':main()
