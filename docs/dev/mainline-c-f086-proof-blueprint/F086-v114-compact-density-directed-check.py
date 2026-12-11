"""F086 V114: exact directed bound, not a Lean or PP certificate."""
from fractions import Fraction as F
from math import ceil

b=F(38147,64000)
e=F(1,1024)
tau=F(19,98304)
r=F(19057,98304)
cap=F(153,256)
theta=F(299,500)
h=F(39,400)
W=b/h-5
D=F(3,8)+(theta-cap+3*tau/8)/h
base=4/b*(1+(b/r-3)**2/4)
Q=2**80
n=2048

def log_bounds(x):
    assert x>=1
    z=(x-1)/(x+1)
    z2=z*z
    p=z
    s=F(0)
    for j in range(16):
        s+=2*p/(2*j+1)
        p*=z2
    return s,s+2*p/(33*(1-z2))

def f_bounds(v):
    v=max(F(0),v)
    l,u=log_bounds(1+v)
    return l/(2+v),u/(2+v)

assert 0<W<2
assert 0<D<W
a=0
for i in range(n):
    lo=W*i/n
    hi=W*(i+1)/n
    t=W-lo
    g=t-log_bounds(1+t)[0]
    diff=f_bounds(hi)[1]-f_bounds(lo-D)[0]
    assert g>=0 and diff>=0
    a+=ceil(Q*2/b*(hi-lo)*g*diff)
correction=F(a,Q)
total=base+correction+F(1,10000)
assert a==48038561025269649369187
assert total<F(6761767,1000000)
print("h",h,"W",W,"D",D,"base",base)
print("correction Q80 numerator",a)
print("total",total,"strict gap",F(6761767,1000000)-total)
