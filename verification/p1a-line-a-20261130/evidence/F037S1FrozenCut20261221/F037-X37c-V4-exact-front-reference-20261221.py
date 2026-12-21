#!/usr/bin/env python3
"""F037 X37a/X37c rank <=3 rational reference; not whole-policy or kernel proof."""
from fractions import Fraction as Q
from math import ceil, lcm

MU, RHO, THETA, LAMBDA = Q(25,128), Q(19,96), Q(299,500), Q(153,256)

def A(t): return (1+t)/2
def C(t): return Q(57,64)-3*t/2
def v(t): return min(A(t), C(t))
def W(t): return LAMBDA-3*t/8
def inf_v(l,u): return min(A(l), C(u))
def need(cond, msg):
    if not cond: raise ValueError(msg)

def front(m, e, t, extra_divisors=()):
    """Return (retained, original stage-labelled branch, physical cap, selected slots).
    Width <=e/20. Can refine for immutable archive box endpoints; not a new policy input.
    Aux license cap is not stored as physical. For high G5/G6 take these exact
    whole-box *inner* implementations, not an equality claim with historical point caps.
    The rank-3 G6 upper boundary automatically avoids touching y=z in this candidate.
    """
    h = Q(1,2**m)
    a = RHO-256*h
    need(m>=48 and 0<e<=h**4, 'V4 prefix parameters')
    need(len(t)<=3 and all(0<x<RHO for x in t)
         and all(t[i]>t[i+1] for i in range(len(t)-1)), 'strict real lift domain')
    if not t: return (True, 'empty', None, ())
    x=t[0]
    if x>=a: return (False, 'first_stop', None, ())
    if len(t)==1: return (True, 'rank1', None, ())
    d0=lcm(h.denominator,MU.denominator,a.denominator,RHO.denominator,*extra_divisors)
    d=d0*ceil(20/(e*d0))
    def B(u, mu_left=False):
        i=(u*d).__floor__()-(1 if mu_left and u==MU else 0)
        return (Q(i,d),Q(i+1,d))
    (xl,X),(yl,Y)=B(x, True),B(t[1])
    Lx=inf_v(xl,X)-2*e
    if x>MU:
        # Reject closed-boundary G5 boxes; for fixed strict interiors refinement eventually hits.
        new2=inf_v(yl,Y)-2*e
        g5=(MU<xl and Q(25,32)-3*xl<yl and Y<xl and new2>Lx)
        if g5:
            return (len(t)==2 or x+t[1]+3*t[2]<new2,'G5',new2,(2,))
        if len(t)==2: return (True,'upper_pending',Lx,(1,))
        zl,Z=B(t[2])
        lb,ub=yl+zl,Y+Z
        new3=inf_v(lb,ub)-2*e
        g6=(MU<xl and Q(25,32)-3*xl<lb and ub<xl and 13*zl>=5*Y and Z<yl and new3>Lx)
        cap,kind,slots=(new3,'G6',(2,3)) if g6 else (Lx,'upper_inherit',(1,))
    else:
        if len(t)==2: return (True,'lower_pending',None,())
        z=t[2]
        if x<h: cap,kind,slots=W(h)-2*e,'small_W',()
        elif z<h: cap,kind,slots=Lx,'small_1',(1,)
        else:
            _,Z=B(z)
            choices=(A(X),v(X+Y),v(X+Z),v(Y+Z),v(X+Y+Z),W(Z))
            k=max(range(6), key=lambda j:(choices[j],-j))
            slots=((1,),(1,2),(1,3),(2,3),(1,2,3),())[k]
            cap=choices[k]-2*e
            if k==5 and A(X)>=choices[k]-3*e/2:
                kind,slots='W_to_1',(1,)
            else: kind='low_W' if k==5 else 'low_V'
    return (x+t[1]+3*t[2]<cap,kind,cap,slots)

def verify():
    m=48; h=Q(1,2**m); e=h**4
    x,y=Q(197,1000),Q(194,1000)
    old=v(y); z=(old-x-y-e)/3
    delta=256*h
    need(MU<x<RHO-delta and Q(25,32)-3*x<y<x and Q(3,16)<y and 0<z<y,'G5 true real region')
    mesh=RHO/1025
    qt=((x/mesh).__floor__()+1)*mesh
    need(qt<=RHO-4*e and 3*x<THETA-2*e,'historical first gate')
    old_admits=(x+y+z<old and 3*x<old and x+y+3*z<old)
    got=front(m,e,(x,y,z),(204800,800))
    need(old_admits and got[1]=='G5' and not got[0] and got[2]<=old-2*e,'historical versus V4 actual rank 3')
    print('rank3-open-mismatch: old accepts; V4 rejects; old_cap=597/1000; cube=old_cap-e')
    need(front(m,e,(x,Q(113,1000),Q(81,1000)))[0:2]==(True,'G6'),'G6 branch')
    need(front(m,e,(RHO-delta,))[0:2]==(False,'first_stop'),'strict first cut')
    need(front(m,e,(MU,Q(1,10),Q(7,200)))[1].startswith(('low_','W_')),'mu to lower branch')
    need(front(m,e,(h/2,h/4,h/8))[0:2]==(True,'small_W'),'small blind tail')
    need(front(m,e,(Q(15,100),Q(8,100),h/8))[0:2]==(True,'small_1'),'small third tail')
    # Exact ReviewPolicy same-grid stress case: y,z share the same coarse interval.
    # The canonical mesh is generally different; pick local examples already rational,
    # then check a witness whose two positions share an actual canonical interval.
    step=Q(1,lcm(h.denominator,MU.denominator,(RHO-delta).denominator,RHO.denominator)
            *ceil(20/(e*lcm(h.denominator,MU.denominator,(RHO-delta).denominator,RHO.denominator))))
    base=((Q(8,100)/step).__floor__())*step
    yt,zt=base+3*step/4,base+step/4
    got=front(m,e,(Q(15,100),yt,zt))
    need(got[0:2]==(True,'low_V') and got[3]==(2,3) and got[2]>Q(5799,10000),'same-grid right corner')
    print('rank1/2/3 front regression PASS: G5, G6, right-corner same grid, mu, h, first stop')
    print('open-domain extension to actual primes is proved separately; no finite higher rows or Lean replay')
if __name__=='__main__': verify()
