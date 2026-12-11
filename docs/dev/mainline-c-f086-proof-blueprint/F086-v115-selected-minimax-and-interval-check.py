"""F086 V115 exact finite selected-state and direct interval witnesses."""
from fractions import Fraction as F
from itertools import product
L,H=F(49301,256000),F(50233,256000)
b0=F(38147,64000)
M=b0+F(1,8192)
tau=F(19,98304)
h=F(39,400)
r=F(19057,98304)

def check_word(t):
    assert all(t[i]>t[i+1]>0 for i in range(len(t)-1))
    assert t[0]<r and t[2]<h
    assert all(sum(t[:i])+3*t[i]<b0 for i in range(0,len(t),2))
    assert sum(t)<b0

# Minimax DP on exact rational selected prefix sums.
def selected_states(t):
    S=F(0)
    G={F(0):(F(0),())}
    for i,w in enumerate(t):
        nxt={}
        def put(a,g,I):
            if a<=H and (a not in nxt or g<nxt[a][0]):
                nxt[a]=(g,I)
        for a,(g,I) in G.items():
            put(a+w,g,I+(i,))
            put(a,max(g,S-a+2*w),I)
        S+=w
        G=nxt
    return G

t=[F(i,10000) for i in [1139,1031,863,766,678,448,215,203,190,186]]
check_word(t)
assert not any(L<=sum(t[i] for i in range(n) if i!=k)<=H
               for n in range(1,len(t)+1) for k in range(-1,n))
G=selected_states(t)
assert any(L<=a<=H and a+g<=M for a,(g,I) in G.items())
I={2,4,6,7}
b=sum(t[i] for i in I)
o=F(0)
gates=[]
for i,w in enumerate(t):
    if i not in I:
        gates.append(b+o+2*w)
        o+=w
assert b==F(1959,10000) and max(gates)==F(1181,2000)<M

# No selected subset in the narrow band, but direct medium intervals overlap.
t=[F(i,100) for i in [15,14,9,8,4,3,2]]
check_word(t)
assert not any(L<=a<=H for a in selected_states(t))
s=F(1,1000000)
ints=[]
for ass in product(range(3),repeat=len(t)):
    a,b,c=[sum((w for i,w in enumerate(t) if ass[i]==j),F(0)) for j in range(3)]
    lo=a+2*s
    hi=min((1-9*s-b-2*c)/2,
           2-16*s-F(7,32)-a-5*b-2*c,
           F(16,23)*(2-16*s-a-F(73,16)*b-F(39,16)*c))
    if lo<=hi:
        ints.append((lo,hi))
merged=[]
for lo,hi in sorted(ints):
    if merged and lo<=merged[-1][1]:
        merged[-1]=(merged[-1][0],max(hi,merged[-1][1]))
    else:
        merged.append((lo,hi))
assert merged==[(F(1,500000),F(879991,2000000)),
                (F(220001,500000),F(889991,2000000))]
assert any(lo<=F(1,1000) and hi>=F(1,3) for lo,hi in merged)
print("V115 exact illustrative geometry checks PASS")
print("direct intervals",merged)
