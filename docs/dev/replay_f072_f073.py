"""Independent integer replay of frozen 1106 restoration boxes.
Source: sieve-appendix.tex sv:restore-gates, sv:restoration-density,
sv:slab-volume; proof-library/source/lower-fourth-restoration-slanted-20261009.tex.
No floating-point arithmetic enters any gate or floor. Not a Lean proof.
"""
from fractions import Fraction as F
from math import lcm, ceil, floor
from itertools import product
import json, time

N=800; M=8
D=lcm(448,256,78*N,64*N,8*N); d=D//N
nu=D*249//448; Lam=D*153//256
r0=(F(249,448)-F(19,125))/9
first=ceil(N*r0); last=floor(N*F(19,125))-1
Q=1<<80; QL=1<<112; w=M*d
# v_-(b)=min((1+b)/2,57/64-3*b/2). The middle plane is redundant:
# at the intersection 25/128 it is above both, and stays above the
# relevant smaller line on each side. All source endpoint values are
# exact in units D (also calculate the middle plane for the infimum).
def left(k): return (D+d*k)//2
def right(k): return D*57//64-3*d*k//2
def mid(k): return (32*D-34*d*k)//39

def upper(k,r):
    # sup of the actual tent on [k/N,(k+r)/N]
    return min(Lam,left(k+r),right(k))

def low(k,r):
    return min(left(k),mid(k+r),right(k+r))

U={(k,r):upper(k,r) for r in (1,2,3) for k in range(0,3*(last+1)+1)}
V={(k,r):low(k,r) for r in (1,2,3,4) for k in range(0,4*(last+1)+1)}

coeffs=[0]*7
for bits in product((0,1), repeat=4):
    coeffs[sum(bits[:3])+3*bits[3]]+=(-1)**sum(bits)
assert coeffs==[1,-3,3,-2,3,-3,1]
def cdf(x):
    return sum(co*max(x-i*w,0)**4 for i,co in enumerate(coeffs))
assert cdf(6*w)==72*w**4 and cdf(3*w)==36*w**4

def logfloor(a,b):
    z=a-2*b
    assert 0<z and 3*z<a
    return sum((2*QL*z**(2*j+1))//((2*j+1)*a**(2*j+1)) for j in range(8))

def whole_floor(c,Aplus,l,P):
    b=d*(l+1); a=2*b+c-Aplus
    return (4*N*b*logfloor(a,b)*Q)//(a*QL*P)

start=time.monotonic(); boxes=layers=whole=old_preferred=0
slab_total=old_total=total=0
min_history=min_full=min_selected=min_parent=None
min_s=F(3); max_s=F(2)
count_history=0
# numerical scan, lexicographic indexing with exactly the original decreasing slots
for i in range(first+3,last+1):
  for j in range(first+2,i):
    hist=nu-d*(i+1+3*(j+1))
    if hist<=0: continue
    for k in range(first+1,j):
      U3=max(nu,Lam-3*d*k//8,
             U[i,1],U[j,1],U[k,1],U[i+j,2],U[i+k,2],U[j+k,2],U[i+j+k,3])
      for l in range(first,k):
        count_history+=1
        coords=(i,j,k,l); hi=tuple(x+1 for x in coords)
        full=d*max(2*hi[0],hi[0]+2*hi[1],hi[0]+hi[1]+2*hi[2],sum(hi[:3])+2*hi[3])
        chosen=None
        for m in range(8,16): # masks containing fourth slot (bit 3)
          ids=[q for q in range(4) if m>>q&1]
          cnt=len(ids); B=sum(coords[q] for q in ids)
          c=V[B,cnt]-1
          if c<=U3 or c<=full: continue
          bsum=sum(hi[q] for q in ids)
          rem=0; G=0
          for q in range(4):
            if m>>q&1==0:
              G=max(G,bsum+rem+2*hi[q]); rem+=hi[q]
          G*=d
          if c<=G: continue
          if chosen is None or c>chosen[0]: chosen=(c,m,G)
        if chosen is None: continue
        c,mask,G=chosen
        A0=d*(i+j+k+3*l); A1=A0+6*d
        a0=max(A0,U3+1); am=min(A1,c-1)
        if am<=a0: continue
        assert c<=Lam and c>U3 and c>full and c>G
        # same positive history buffer for every actual selected box
        min_history=hist if min_history is None else min(min_history,hist)
        min_full=c-full if min_full is None else min(min_full,c-full)
        min_selected=c-G if min_selected is None else min(min_selected,c-G)
        min_parent=c-U3 if min_parent is None else min(min_parent,c-U3)
        P=hi[0]*hi[1]*hi[2]*hi[3]**2
        b=M*d*(l+1)
        prev=cdf(M*(a0-A0)); subtotal=0
        for q in range(1,M+1):
          aj=M*a0+q*(am-a0)
          x=aj-M*A0
          cv=cdf(x); vol=cv-prev; prev=cv
          a=2*b+M*c-aj
          assert 0<vol and 2*b<a<3*b
          L=logfloor(a,b)
          subtotal+=(N*b*L*Q*vol)//(18*w**4*a*QL*P)
        # original whole strategy uses only boxes with strict old and new gates everywhere
        of=0
        if A0>U3 and A1<c:
          whole+=1
          of=whole_floor(c,A1,l,P)
        if of>subtotal: old_preferred+=1
        old_total+=of; slab_total+=subtotal; total+=max(of,subtotal)
        boxes+=1; layers+=M
        # actual s bounds use exact clipped extremes and smallest last exponent
        sLo=F(2)+F(c-am,d*(l+1)); sHi=F(2)+F(c-a0,d*l)
        assert 2<sLo<=sHi<3
        min_s=min(min_s,sLo); max_s=max(max_s,sHi)
result=dict(mesh=N,layers_per_box=M,D=D,history_boxes_scanned=count_history,boxes=boxes,layers=layers,whole_eligible=whole,old_preferred=old_preferred,
  min_history_units=min_history,min_full_units=min_full,min_selected_units=min_selected,min_parent_units=min_parent,
  common_history_buffer=str(F(min_history,D)),min_residual=str(min_s),max_residual=str(max_s),
  slab_numerator=slab_total,whole_numerator=old_total,selected_numerator=total,denominator=Q,
  saved_author_numerator=5900940623085383187303,saved_old_numerator=2766233353657160051203,
  difference_from_author=total-5900940623085383187303,elapsed_seconds=round(time.monotonic()-start,3))
assert boxes==98668 and layers==789344 and whole==41764
assert old_total==2766233353657160051203
assert total==5900940623085383187303 and total==slab_total
assert min_history==11232 and min(min_full,min_selected,min_parent)>0
print(json.dumps(result,indent=2))
