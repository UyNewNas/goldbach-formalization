#!/usr/bin/env python3
"""V4 actual rank-five selector on original G1/G2/G3 geometry, no price replay."""
from fractions import Fraction as Q
from importlib.util import spec_from_file_location, module_from_spec
from io import BytesIO
from math import ceil, comb, lcm
from pathlib import Path
from hashlib import sha1, sha256
from functools import lru_cache
import argparse, json, zipfile
import numpy as np

ROOT='chen-numerical-evidence-20261010-renewal-v2/'
FRONT='2ad755079b5cc7e4770cb719cce29f0a581b713f2f1df3b130d9456523ae9152'
FIXTURES='d5eff2b10a2154bbb8f87fbd6d24f01af37d4cf0'
OLD='2473b7457e09eb67b4f0b99a7c58c4a52ccd5262d8bf28138f638dd562428d6e'
G1='dc004c1bc500101ed2d38c71f186cd6b9e1d4d90824e85cc1dddb7e843c3eb2b'
WIRE4='561f5dc9ff2f6d64ba739de830511f6f68bf1f7be0c724655a8435c7edb914da'
SOURCE={
 'C': ('certify_fifth_prefix_new_coverage.json','66c24d8e080d1d8132a4a9cda50cd28970f33b72bb81c6784806d39f9dd23829','accepted_new_boxes',400),
 'F': ('certify_fifth_prefix_new_coverage_refinement.json','136cc7208b818ad6b9577177f80bf0b59736ad026d2c997ace9cf0c748a5cee6','accepted_new_fine_boxes',800)}
def ck(ok,why):
    if not ok: raise ValueError(why)
def SHA(b): return sha256(b).hexdigest()
def gitblob(b): return sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
def fs(q): return q.numerator//q.denominator
def bits(mask,k): return tuple(i for i in range(k) if mask>>i&1)
def own(t,grid): return tuple(fs(v*grid) for v in t)
def parent400(lo): return tuple(x//2 for x in lo)
def cap(t,I): return min((1+sum(t[i] for i in I))/2,Q(57,64)-3*sum(t[i] for i in I)/2)
def W(z): return Q(153,256)-3*z/8
def H3(t): return t[0]+t[1]+3*t[2]
def H5(t): return sum(t[:4])+3*t[4]
def R4(t): return max([W(t[2])]+[cap(t[:4],bits(m,4)) for m in range(1,16)])
def gamma(t): return max([W(t[2])]+[cap(t[:3],bits(m,3)) for m in (1,3,5,6,7)])

def lexrank(c):
    """Original 400 producer orders increasing combinations from range(8,78)."""
    ck(len(c)==5 and all(8<=x<78 for x in c) and all(x<y for x,y in zip(c,c[1:])),'combination')
    return sum(sum(comb(77-j,4-i) for j in range(8 if i==0 else c[i-1]+1,c[i]))
               for i in range(5))
PRE=np.asarray([[sum(comb(77-u,4-i) for u in range(8,j)) for j in range(79)] for i in range(5)],dtype=np.int64)
def bulk_rank(c):
    ck(np.all((8<=c)&(c<78)) and np.all(c[:,1:]>c[:,:-1]),'block coarse order')
    low=np.concatenate([np.full((len(c),1),8,dtype=np.int64), c[:,:-1]+1],axis=1)
    js=np.arange(5)
    return (PRE[js,c]-PRE[js,low]).sum(axis=1)

class Tape:
    def __init__(self,archive,front_path,fixture_path):
        self.z=zipfile.ZipFile(archive)
        b=Path(front_path).read_bytes(); ck(SHA(b)==FRONT,'front exact source pin')
        # Exec only this expected file's exact pinned bytes; never transport code from any NPZ.
        self.front={};exec(compile(b,str(front_path),'exec'),self.front)
        b=Path(fixture_path).read_bytes(); ck(gitblob(b)==FIXTURES,'G3 fixtures exact Git blob')
        self.fixtures={o['block']:o for o in json.loads(b)['blocks']};ck(len(self.fixtures)==94,'94 fixture markers')
        self.groups={}
        for g,(p,s,k,_) in SOURCE.items():
            self.groups[g]=json.loads(self.raw('goldbach-research/'+p,s))
            ck(len(self.groups[g]['blocks'])==47,'47 membership blocks')
        b=self.raw('goldbach-research/fifth-prefix-jensen-accepted-witness.npz',OLD)
        self.old=np.load(BytesIO(b),allow_pickle=False)['cells']
        ck(self.old.dtype==np.dtype('<i8') and self.old.shape==(292633,10),'G2 ABI')
        b=self.raw('goldbach-research/fourth-prefix-stronger-certified-boxes.npz',G1)
        with np.load(BytesIO(b),allow_pickle=False) as f:
            self.lo,self.hi,self.m=(f[x].astype('int64') for x in ('lo','hi','winner'))
        ck(self.lo.shape==self.hi.shape==(3699127,4) and self.m.shape==(3699127,),'G1 ABI')
    def raw(self,p,s):
        b=self.z.read(ROOT+p);ck(SHA(b)==s,p);return b
    @lru_cache(maxsize=4)
    def block(self,g,i):
        d=self.groups[g]; q=d['blocks'][i]; k=SOURCE[g][2]
        f=self.fixtures[f'{g}{i:04d}']; p=f"goldbach-research/{d['block_directory']}/block-{i:04d}.npz"
        ck((f['input_original'],f['original_npz_sha256'],f['source_count'])==(p,q['witness_sha256'],q[k]),'2 manifest alignment')
        b=self.raw(p,q['witness_sha256'])
        with zipfile.ZipFile(BytesIO(b)) as z:
            ck(z.namelist()==[a['source_member'] for a in f['members']],'member count')
            for a in f['members']:
                data=z.read(a['source_member']);ck((len(data),SHA(data))==(a['bytes'],a['sha256']),a['staged'])
                if a['source_member']=='cells.npy':
                    rows=np.load(BytesIO(data),allow_pickle=False)
        n=SOURCE[g][3]
        ck(rows.dtype==np.dtype('<i8') and rows.shape==(q[k],10) and np.all(rows[:,0]==n),'G3 ABI and grid')
        c=rows[:,1:6][:,::-1]//(2 if g=='F' else 1)
        rk=bulk_rank(c);ck(np.all((q['start']<=rk)&(rk<q['stop'])),'all source positions in exact insertion block')
        return rows
    def audit(self):
        dtype=np.dtype([('lo','<u2',(4,)),('hi','<u2',(4,)),('m','u1')])
        v=np.empty(len(self.m),dtype=dtype);v['lo']=self.lo;v['hi']=self.hi;v['m']=self.m
        ck(len(v.tobytes())==62885159 and SHA(v.tobytes())==WIRE4,'G1 actual Lean wire blob')
        counts=[sum(len(self.block(g,i)) for i in range(47)) for g in ('C','F')]
        ck(counts==[43236,1720184],'aggregate G3 row counts')
        print('AUTH: G1 true wire SHA, G2 true NPZ SHA, 94/94 G3 NPZ and 188/188 NPY, exact block placement',counts)
    @staticmethod
    def rows_at(x,k):
        ids=np.flatnonzero((x[:,1:6]==k).all(1))
        return [(int(i),tuple(map(int,x[i]))) for i in ids]
    def row5(self,t):
        k4=own(t,400);k8=own(t,800);ck(k4==parent400(k8),'half-open key correspondence')
        hits=[('O',i,r) for i,r in self.rows_at(self.old,k4)]
        if all(8<=x<78 for x in k4) and all(x>y for x,y in zip(k4,k4[1:])):
            k=lexrank(k4[::-1])
            for g,key in [('C',k4),('F',k8)]:
                j=k//262144
                s=self.groups[g]['blocks'][j]
                ck(s['start']<=k<s['stop'],'rank block')
                hits.extend((f'{g}{j:04d}',i,r) for i,r in self.rows_at(self.block(g,j),key))
        ck(len(hits)<=1,'archive must not deduplicate multiple owners')
        return hits[0] if hits else None
    def row4(self,t):
        j=np.asarray(own(t,204800));sel=np.flatnonzero(((self.lo<=j)&(j<self.hi)).all(1))
        ck(len(sel)<=1,'original G1 half-open owner')
        if len(sel)==0:return None
        i=int(sel[0]);return (i,tuple(self.lo[i].tolist()),tuple(self.hi[i].tolist()),int(self.m[i]))

# Exact portable interpretation of the old integer admission on one pinned raw G1 row.
def originalAdmission4(raw):
    _,ll,hh,mask=raw
    lo=tuple(Q(x,204800) for x in ll); hi=tuple(Q(x,204800) for x in hh)
    I=bits(mask,4)
    def A(I):return Q(1,2),tuple(Q(1,2) if i in I else Q(0) for i in range(4))
    def C(I):return Q(57,64),tuple(-Q(3,2) if i in I else Q(0) for i in range(4))
    def sub(a,b):return a[0]-b[0],tuple(x-y for x,y in zip(a[1],b[1]))
    def lower(a):return a[0]+sum(u*(l if u>=0 else h) for u,l,h in zip(a[1],lo,hi))
    def upper(a):return a[0]+sum(u*(h if u>=0 else l) for u,l,h in zip(a[1],lo,hi))
    h3=(0,(1,1,3,0));s4=(0,(1,1,1,1));half=(Q(1,2),(0,0,0,0))
    w=(Q(153,256),(0,0,-Q(3,8),0))
    old=[(A(bits(m,4)),C(bits(m,4))) for m in (1,3,7,5,6)]+[(w,w)]
    new=(A(I),C(I))
    full=[(0,tuple(1 if i<j else 2 if i==j else 0 for i in range(4))) for j in range(4)]
    selected=[(0,tuple(int(i in I)+int(i<j and i not in I)+2*int(i==j) for i in range(4)))
              for j in range(4) if j not in I]
    gap=min(max(lower(sub(x,y)) for y in v) for x in new for v in old)
    cube=max(min(lower(sub(y,h3)) for y in v) for v in old)
    gate=min(lower(sub(x,g)) for x in new for g in [half,*full,*selected])
    r0=max(min(upper(sub(y,s4)) for y in v) for v in old)
    r1=max(r0,min(upper(sub(x,s4)) for x in new))
    return (9<=mask<=15 and all(x<y for x,y in zip(lo,hi))
            and all(hi[i+1]<=lo[i] for i in range(3))
            and Q(3,200)<=lo[3] and hi[0]<=Q(39,200)
            and min(gap,cube,gate,r0)>0 and r1<5*lo[3])

def mesh(m,e,extras=()):
    h=Q(1,2**m);d=(Q(19,96)-256*h).denominator
    d=lcm(h.denominator,128,d,96,204800,400,800,*extras)
    return d*ceil(20/(e*d))
def box(t,d):
    j=own(t,d)
    return tuple(Q(x,d) for x in j),tuple(Q(x+1,d) for x in j)
def gates(u,I):
    return [Q(1,2)]+[sum(u[:j])+2*u[j] for j in range(len(u))]+[
      sum(u[i] for i in I)+sum(u[i] for i in range(j) if i not in I)+2*u[j]
      for j in range(len(u)) if j not in I]
def boxcap(lo,hi,I,e):
    return min((1+sum(lo[i] for i in I))/2,Q(57,64)-3*sum(hi[i] for i in I)/2)-2*e

def dispatch(tape,m,e,t,extra_divisors=()):
    ck(len(t)==5 and all(Q(0)<x<Q(19,96) for x in t)
       and all(x>y for x,y in zip(t,t[1:])),'strict real exponent tuple')
    extras=(204800,400,800,*extra_divisors)
    a,branch,base,I=tape.front['front'](m,e,t[:3],extras)
    if not a:return {'retained':False,'rejected_rank':3 if branch!='first_stop' else 1}
    d=mesh(m,e,extra_divisors)
    l,u=box(t,d)
    four=tape.row4(t[:4]);L=base
    if four is not None:
        i,rl,rh,mask=four
        ck(all(Q(x,204800)<=l[j] and u[j]<=Q(y,204800) for j,(x,y) in enumerate(zip(rl,rh))),'G1 aligned')
        J=bits(mask,4);c=boxcap(l[:4],u[:4],J,e)
        if c>L:
            ck(c>max(gates(u[:4],J)),'true G1 new cap guard')
            L,I,branch=c,J,'G1'
    parent=L;parent_label=branch;hit=tape.row5(t)
    if hit:
        _,_,r=hit;n,*rest=r;rawlo=rest[:5];mask=rest[5];J=bits(mask,5)
        ck(len(J)>1 and 4 in J and 16<mask<=31,'strict original fifth mask')
        ck(all(Q(x,n)<=l[j] and u[j]<=Q(x+1,n) for j,x in enumerate(rawlo)),'G2/G3 aligned')
        cap5=boxcap(l,u,J,e)
        if cap5>L:
            ck(cap5>max(gates(u,J)),'true G2/G3 new cap guard')
            L,I,branch=cap5,J,hit[0]
    return {'retained':H5(t)<L,'owner':hit,'G1':None if four is None else four[0],
            'lambda4':parent,'lambda5':L,'parent_label':parent_label,'label':branch,
            'selected':tuple(i+1 for i in I),'H5':H5(t)}

def midpoint(row):
    return tuple(Q(2*x+1,2*row[0]) for x in row[1:6])

def verify(tape):
    m=48;e=Q(1,2**(4*m))
    samples=[('O',5769,tuple(tape.old[5769].tolist())),('C0004',0,tuple(tape.block('C',4)[0].tolist())),
             ('F0001',0,tuple(tape.block('F',1)[0].tolist()))]
    for oid,i,row in samples:
        t=midpoint(row);got=dispatch(tape,m,e,t)
        ck(got['owner']==(oid,i,row),'actual exact sample '+oid)
        print(oid,i,'raw',row,'lambda4 source',got['parent_label'],'last active label',got['label'],'retained',got['retained'])
        if oid=='O':
            ck((R4(t),H5(t),cap(t,(0,4)))==(Q(15104,25600),Q(15136,25600),Q(15200,25600)),'actual G2 threshold')
            ck(got['lambda4']<=R4(t)<got['H5']<got['lambda5'] and got['retained'] and got['G1'] is None,
               'strict rejection by actual old fourth cap, retention by actual new fifth cap')
    # A second original G2 row shares an actual G1 ancestor. The exact competing
    # historical V4 difference is demonstrated on this same strict open prefix.
    i=691; ry=tuple(tape.old[23].tolist())
    t=tuple(Q(int(x+y),409600) for x,y in zip(tape.lo[i],tape.hi[i]))+(midpoint(ry)[4],)
    lo,hi=box(t,mesh(m,e)); t=tuple((l+u)/2 for l,u in zip(lo,hi))
    got=dispatch(tape,m,e,t)
    raw4=tape.row4(t[:4])
    ck(got['owner']==('O',23,ry) and got['G1']==i and got['parent_label']=='G1','same true original G1/G2 ancestor')
    ck(originalAdmission4(raw4),'exact historical integer fourth admission on actual raw G1 691')
    J=bits(int(tape.m[i]),4);point_cap=cap(t[:4],J)-2*e
    ck(sum(t[j] for j in J)>Q(25,128) and got['lambda4']<point_cap,'strict different old variable fourth cap')
    print('G1 691/G2 23: revised physical lambda4 strictly below historical eligible G1 floor on same actual row; revised fifth retained',got['retained'])
    print('NO_PRICE_REPLAY')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for key in ('archive','front','fixtures'):p.add_argument('--'+key,required=True)
    args=p.parse_args()
    tape=Tape(args.archive,args.front,args.fixtures);tape.audit();verify(tape)
