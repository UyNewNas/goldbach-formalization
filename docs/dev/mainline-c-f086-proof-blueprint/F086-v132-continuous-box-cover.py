#!/usr/bin/env python3
"""V132 exact continuous box verifier; pure Python integer arithmetic.
Units 1e-6; boxes contain REAL variables, not just lattice points.
Run standalone; failed boxes are unresolved, not counterexamples.
"""
from itertools import product
from collections import Counter

def verify(N, low, high, budget=1000000):
    cons=[]
    for i in range(N-1):
        row=[0]*(N+1); row[i+1]=1; row[i]=-1
        cons.append((tuple(row),0))
    for i in range(0,N,2):
        row=[int(k<i)+3*int(k==i) for k in range(N)]+[0]
        cons.append((tuple(row),596060))
    cons += [(tuple([-1]*N+[0]),-479990),
             (tuple([1]*N+[0]),596050)]
    assign=[]
    for labels in product(range(3),repeat=N):
        rows=[(tuple([int(g==0) for g in labels]+[-1]),-1),
              (tuple([0 if g==0 else 1 if g==1 else 2 for g in labels]+[2]),999979),
              (tuple([1 if g==0 else 5 if g==1 else 2 for g in labels]+[1]),1781220),
              (tuple([16 if g==0 else 73 if g==1 else 39 for g in labels]+[23]),31999450)]
        assign.append((labels,rows))
    def tight(lo,hi):
        lo=list(lo); hi=list(hi)
        for _ in range(5):
            changed=False
            for a,b in cons:
                m=sum(v*(lo[i] if v>=0 else hi[i]) for i,v in enumerate(a))
                if m>b: return None
                for i,v in enumerate(a):
                    if not v: continue
                    # m uses the earlier box; variable i has not yet been
                    # updated for this row. Its subtraction leaves a lower
                    # bound on the other coordinates even after tightening.
                    rest=m-v*(lo[i] if v>=0 else hi[i]); z=b-rest
                    if v>0:
                        new=z//v+int(z%v!=0)
                        if new<hi[i]: hi[i]=new; changed=True
                    else:
                        new=z//v
                        if new>lo[i]: lo[i]=new; changed=True
                    if lo[i]>hi[i]: return None
            if not changed: break
        return tuple(lo),tuple(hi)
    stack=[(tuple([0]*N+[low]),tuple([194000]*2+[98000]*(N-2)+[high]),0)]
    stats=Counter(); maxd=0; witness=Counter()
    while stack:
        lo,hi,depth=stack.pop(); stats['visited']+=1; maxd=max(maxd,depth)
        z=tight(lo,hi)
        if z is None: stats['empty']+=1; continue
        lo,hi=z
        good=False
        for lab,rows in assign:
            if all(sum(v*(hi[i] if v>=0 else lo[i]) for i,v in enumerate(a))<=b for a,b in rows):
                good=True; witness[lab]+=1; break
        if good: stats['covered']+=1; continue
        i=max(range(N+1),key=lambda i:hi[i]-lo[i]); w=hi[i]-lo[i]
        if w<=1 or stats['visited']>budget:
            return False,dict(stats),maxd,(lo,hi)
        mid=(lo[i]+hi[i])//2
        a=list(hi); a[i]=mid; b=list(lo); b[i]=mid
        stack.append((lo,tuple(a),depth+1))
        stack.append((tuple(b),hi,depth+1))
        stats['split']+=1
    return True,dict(stats),maxd,len(witness)

def direct_maxmargin(word,u,p=10):
    # four weak gates, all margins in units 1/(16*10^6)
    out=[]
    for lab in product(range(3),repeat=len(word)):
        a,b,c=[sum(t for t,g in zip(word,lab) if g==j) for j in range(3)]
        c+=p
        mar=[16*(u-a),16*(1000000-2*u-b-2*c),
             16*(2000000-218750-u-a-5*b-2*c),
             32000000-23*u-16*a-73*b-39*c]
        out.append((min(mar),lab,mar))
    return max(out)

if __name__=='__main__':
    for n,l,h in [(4,100000,140000),(5,100000,140000),
                  (4,98000,100000),(4,280000,304000),
                  (4,200000,220000),(6,100000,140000)]:
        result=verify(n,l,h)
        print(n,l,h,result,flush=True)
        assert result[0]==(n!=6)
    word=[177430,173610,49000,49000,49000,49000]
    for u in (140000,280000,420000,440000):
        print(word,u,direct_maxmargin(word,u))
    assert direct_maxmargin(word,140000)[0]==-10720
    assert direct_maxmargin(word,280000)[0]==134240
