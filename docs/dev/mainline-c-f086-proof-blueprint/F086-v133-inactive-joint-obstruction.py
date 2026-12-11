#!/usr/bin/env python3
from itertools import product
from fractions import Fraction as F
w=[175994,175412,70437,70436,34583,34582]
root=[138030,138020,138010,138000]
q=1000000-sum(root)
assert all(w[i]>w[i+1] for i in range(5))
assert F(max(sum(w[:i])+3*w[i] for i in range(0,6,2)),10**6)<F(38147,64000)
assert F(w[2],10**6)<F(39,400)
assert max(sum(root[:i])+2*t for i,t in enumerate(root))>F(153,256)*10**6
U=sorted(set(sum(r for i,r in enumerate(root+[q]) if mask>>i&1) for mask in range(1,32)))
U=[u for u in U if u<=500000]
assert len(U)==14
for p in [0,10]:
    raw=[]; weil=[]
    for u in U:
        best=-10**20; alt=-10**20
        for lab in product(range(3),repeat=6):
            a,b,c=[sum(t for t,j in zip(w,lab) if j==k) for k in range(3)]
            c+=p
            best=max(best,min(16*(u-a),16*(1000000-2*u-b-2*c),16*(1781250-u-a-5*b-2*c),32000000-23*u-16*a-73*b-39*c))
            alt=max(alt,min(2*(u-a),2*(1000000-2*u-b-2*c),4000000-2*u-5*a-6*b-6*c,4000000-2*a-5*u-9*b-7*c))
        raw.append(best);weil.append(alt)
        print(p,u,best,alt)
    print('max',p,max(raw),max(weil))
    assert max(raw)==(-19184 if p==0 else -19504)
    assert max(weil)==(-70960 if p==0 else -71000)
