"""V117 exact residual-gap DP, illustrative finite check (not universal coverage)."""
from fractions import Fraction as F
p=F(1,100000)
s=F(1,1000000)

def states(t):
    G={F(0):(F(0),())}
    S=F(0)
    for i,w in enumerate(t):
        H={}
        for a,(g,I) in G.items():
            for aa,gg,II in ((a+w,g,I+(i,)),(a,max(g,S-a+2*w),I)):
                if aa not in H or gg<H[aa][0]:
                    H[aa]=(gg,II)
        G=H
        S+=w
    return G

def intervals(t,a,g):
    R=sum(t)
    T=R+p
    rem=R-a
    low=a+2*s
    H3zero=2-16*s-F(7,32)-2*T+a
    H4zero=(32-256*s-39*T+23*a)/23
    cut=(1-9*s-2*T+2*a)/2
    out=[]
    hi=min(cut,H3zero,H4zero)
    if low<=hi:
        out.append((low,hi))
    hi=min((rem-2*T+2*a+1-9*s)/2,
           (5-43*s-F(7,32)-8*T+7*a-3*g)/7,
           (66-562*s-107*T+91*a-34*g)/91,
           H3zero,H4zero)
    lo=max(low,cut)
    if lo<=hi:
        out.append((lo,hi))
    return out

def merge(I):
    L=[]
    for a,b in sorted(I):
        if L and a<=L[-1][1]:
            L[-1]=(L[-1][0],max(b,L[-1][1]))
        else:
            L.append((a,b))
    return L

examples=[
 ([15,14,9,8,4,3,2],100,54,
  [(F(1,500000),F(879971,2000000)),
   (F(220001,500000),F(889971,2000000))]),
 ([1139,1031,863,766,678,448,215,203,190,186],10000,978,
  [(F(1,500000),F(855771,2000000))])
]
for vals,den,count,expected in examples:
    t=[F(x,den) for x in vals]
    R=sum(t)
    assert all(t[i]>t[i+1]>0 for i in range(len(t)-1))
    assert t[2]<F(39,400)
    assert all(sum(t[:i])+3*t[i]<F(38147,64000)
               for i in range(0,len(t),2))
    G=states(t)
    assert len(G)==count
    I=[]
    for a,(z,ind) in G.items():
        gap=max(0,z-(R-a))
        # Independent exact check on residual subset sums of witness.
        E={F(0)}
        for i,w in enumerate(t):
            if i not in ind:
                E|={v+w for v in E}
        E=sorted(E)
        actual=max((y-x for x,y in zip(E,E[1:])),default=0)
        assert gap==actual
        I.extend(intervals(t,a,gap))
    result=merge(I)
    assert result==expected
    assert any(lo<=F(1,1000) and hi>=F(1,3) for lo,hi in result)
    print("states",count,"sufficient intervals",result)

Lroot=F(3,5)-4*F(417,5000)
u26=Lroot/2*F(5,6)**25
assert u26<F(3,2000)
assert u26==F(17642974853515625,12635683568857645056)
print("u26",u26)
