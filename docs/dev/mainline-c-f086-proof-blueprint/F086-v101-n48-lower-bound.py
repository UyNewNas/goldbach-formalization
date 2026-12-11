"""Exact rational lower-bound diagnostic. No floating-point value enters any test."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial
D=245000
edges=[20433+763*i for i in range(50)]
assert edges[0]==F(417,5000)*D and edges[-1]==F(59,250)*D
h=37240
assert h==F(19,125)*D
K=F(67619,10000)
Q=2**60
N=0
active=0
total=0
byx={}
for js in combinations_with_replacement(range(49),4):
    j=js[::-1]
    l=[edges[i] for i in j]
    r=[edges[i+1] for i in j]
    if l[1]>=h:continue
    rr=r.copy()
    if r[1]>h:
        for i in range(4):
            if j[i]==j[1]: rr[i]=h
    if min(rr[i]-l[i] for i in range(4))<=0:continue
    Rmax=0
    hi=[512*v for v in r]
    lo=[512*v for v in l]
    E=512*D
    squares=[sum(hi[:i])+2*hi[i] for i in range(4)]
    for m in range(1,17):
        if m==16:
            cap=153*E//256-3*hi[2]//8
            if (E+hi[0])//2>=cap or 128*hi[0]>=25*E:continue
        else:
            sl=sum(lo[i] for i in range(4) if m>>i&1)
            sh=sum(hi[i] for i in range(4) if m>>i&1)
            cap=min((E+sl)//2,57*E//64-3*sh//2)
            if any(sh+sum(hi[k] for k in range(i) if not m>>k&1)+2*hi[i]>=cap for i in range(4) if not m>>i&1):continue
        if cap<=E//2 or max(squares)>=cap:continue
        Rmax=max(Rmax,cap-sum(hi))
    umin=F(D-sum(r),r[2])
    umax=F(D-sum(l),l[2])
    assert umin>=1
    if umax<=2: om=1/umax
    elif umin>=F(5,2):om=F(279,500)
    elif umin>=2:om=min(F(279,500),(1+2*(umin-2)/umin)/umin)
    else:om=F(1,2)
    val=K*om*D/r[2]
    if Rmax>0:
        val=min(val,F(4*E,Rmax))
        active+=1
    mass=F(1)
    for i in range(4):mass*=F(2*(rr[i]-l[i]),rr[i]+l[i])
    for j0 in set(j):mass/=factorial(j.count(j0))
    term=mass*val
    z=term.numerator*Q//term.denominator
    total+=z
    N+=1
    byx[j[0]]=byx.get(j[0],0)+z
saved=F(408427750921032759710349,2**79)
assert (N,active,total)==(74750,10558,780170804637802056)
assert F(total,Q)>saved
print("rows",N,"active",active,"Q60 sum",total)
print("lower",F(total,Q),"saved",saved,"difference",F(total,Q)-saved)
print("byx",sorted(byx.items()))
