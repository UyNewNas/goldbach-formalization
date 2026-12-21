#!/usr/bin/env python3
"""Original V4 1-7 selector, G4 + every one of thirty true rank-six actions."""
from hashlib import sha1, sha256
from fractions import Fraction as Q
from pathlib import Path
from io import BytesIO
from itertools import product
from bisect import bisect_left
import argparse, json, re, zipfile
import numpy as np

RANK5='cafc9ac66929d854873c4ece844a223c2dcc41657c1072b24e6126a8e7de342b'
LATER='888e209355838ba91c9ff1d015ff8644b168bf4c4054dc94a2ecf1d978644578'
LATER_BLOB='00430bac212b2d4aa73007bd7390b67a2450d4c9'
G4_P='sixth-prefix-expanded-cover-400.npz'
G4='6ff19eba0509943fe56b269cbf867681fdff34b150818267bcf8ab52227d134d'
G4_CELLS='406623527077e0cd424f2098713e70125795eafbee758d21f16d19d89dfb9be8'
OLD=(
 (654,'sixth-license-family-20261009-exact.witness.json','1b5d382a8408844ae2bd6b046cfca1dbe69ad2dc487bc2c346fa63ed552cee26','single',4),
 (657,'sixth-license-family-20261009-mask50-residual.witness.json','4963b92429c56d48eecd122bcd6cfb92724792a79d5c4fae6bcd1a433ccc330d','single',2),
 (718,'sixth-pair12-ascending-cell-20261009.navigation.json','46ddb469db1a268dc71e8edc697701b874b917cd4a8bfa11aeeb33d4b4048a15','pair12',1),
 (723,'sixth-pair17-winner-20261009-exact.witness.json','b49793c95af4c365d26db27e3805b1201dc38b3af375c87d58fa5fdeb76cebbd','pair17',2),
 (734,'sixth-tent33-ascending-20261009.witness.json','ee7581a2069a0d0df98e08ba5660d5756d6a8ffb1a939f1f3e7debb80e48fcc4','tent33',2))
# Independently matched 19 affidavit/source pieces (X32b/result + prior affine audit).
# No 0647 price-only row appears. IDs are original Lean literal positions, NOT update order.
LATER_ID=((741,0),(741,1),(749,0),(749,1),(757,0),(757,1),(678,0),(690,0),
          (698,0),(698,3),(706,0),(706,1),(706,2),(706,3),(702,0),
          (712,0),(712,1),(712,2),(712,3))
ETA=Q(1,1000000); MU=Q(25,128); CAP=Q(153,256)
G4CUTOFF=Q(1,50); SMALL=Q(53,4608); LINE=tuple(tuple(Q(j==i+1) for j in range(7)) for i in range(6))
def ck(ok,s):
    if not ok:raise ValueError(s)
def SHA(b):return sha256(b).hexdigest()
def blob(b):return sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
def bits(m):return tuple(i for i in range(6) if m>>i&1)
def cn(u): return (Q(u),)+(Q(0),)*6
def add(*v):return tuple(map(sum,zip(cn(0),*v))) if v else cn(0)
def mm(a,v):return tuple(a*x for x in v)
def sub(a,b):return add(a,mm(-1,b))
def ev(a,t):return a[0]+sum(v*w for v,w in zip(a[1:],t))
def bound(a,l,u,upper=False):
    return a[0]+sum(c*(u[i] if (c>=0)==upper else l[i]) for i,c in enumerate(a[1:]))
def lo(a,l,u):return bound(a,l,u)
def bsum(m):return add(*(LINE[i] for i in bits(m)))
def A(m):return mm(Q(1,2),add(cn(1),bsum(m)))
def D(m):return sub(cn(Q(57,64)),mm(Q(3,2),bsum(m)))
def tent(m,t):return min(ev(A(m),t),ev(D(m),t))
S=bsum(63); S5=bsum(31); H3=add(LINE[0],LINE[1],mm(3,LINE[2]))
H5=add(bsum(15),mm(3,LINE[4])); T=add(S,mm(3,LINE[5])); W=sub(cn(CAP),mm(Q(3,8),LINE[2]))
CH=(LINE[0],LINE[1],LINE[2],sub(A(1),S5),sub(A(1),H5),LINE[5])
CMP=(A(1),D(33),A(34),D(17))
def chartrow(a):return add(cn(a[0]),*(mm(v,x) for v,x in zip(a[1:],CH)))
def physical(q):
    x,y,z,a,c,r=q;return x,y,z,(1-x)/2-y-z-3*a/2+c/2,(a-c)/2,r
def full_gates(mask):
    I=bits(mask)
    return ([cn(Q(1,2))]
            +[add(*LINE[:j],mm(2,LINE[j])) for j in range(6)]
            +[add(bsum(mask),*(LINE[i] for i in range(j) if i not in I),mm(2,LINE[j]))
              for j in range(6) if j not in I])
def r5(t):return max(ev(W,t),*(tent(m,t) for m in range(1,32)))
def r6(t):return max(ev(W,t),*(tent(m,t) for m in range(1,64)))
def key(t,n):return tuple((x*n).__floor__() for x in t)
def label(k):return f'{k[0]:04d}.{k[1]}'
def oldrows(c,mapped):
    src=tuple(tuple(map(Q,w['affine'])) for w in c['affine_constraints'])
    ck(all(any(a[1:]) or a[0]>0 for a in src),'record true walls vs invariant identities')
    return tuple(chartrow(r) if mapped else r for r in src)
def read_rank5(path):
    b=Path(path).read_bytes();ck(SHA(b)==RANK5,'exact prior rank5 reference')
    scope={'__name__':'F037_rank5'};exec(compile(b,str(path),'exec'),scope);return scope

class Tape6:
    def __init__(self,tape5,rank5,later):
        self.five=tape5;self.r5mod=rank5
        b=tape5.raw('goldbach-research/'+G4_P,G4)
        with zipfile.ZipFile(BytesIO(b)) as z:
            ck(z.namelist()==['cells.npy'],'G4 payload name'); c=z.read('cells.npy')
        ck(len(c)==55625280 and SHA(c)==G4_CELLS,'G4 authentic NPY')
        self.g4=np.load(BytesIO(c),allow_pickle=False)
        ck(self.g4.shape==(632104,11) and self.g4.dtype==np.dtype('<i8'),'G4 shape')
        self.entries={}
        self.examples={}
        for rec,p,d,kind,number in OLD:
            obj=json.loads(tape5.raw('goldbach-research/'+p,d)); rows=obj.get('cells',[obj])
            ck(len(rows)==number,p)
            for j,c in enumerate(rows):
                I=int(c.get('selected_mask',33)); mapped=kind!='pair12'
                cap=sub(A(33) if kind=='tent33' else T,cn(ETA))
                mid=tuple(map(Q,c.get('strict_center',c.get('center'))))
                a={'single':A(1),'pair12':A(12),'pair17':D(17),'tent33':A(1)}[kind]
                self.entries[rec,j]=(I,cap,a,oldrows(c,mapped),kind)
                self.examples[rec,j]=physical(mid) if mapped else mid
        self.install_later(later)
        ck(len(self.entries)==30 and not any(i[0]==647 for i in self.entries),'11+19 genuine actions, no correction')
    def install_later(self,b):
        ck(SHA(b)==LATER and blob(b)==LATER_BLOB,'all original 19 actions exact literal CRLF bytes')
        txt=b.decode()
        meta={}
        for k in ('stage','mask','descending','mapped','comparisonChart','licenseIndex'):
            a=re.search(r'def '+k+r' :[^\n]*\n[\s\S]*?!\[([\s\S]*?)\]',txt)
            ck(a is not None,'literal '+k)
            meta[k]=re.sub(r'\s','',a.group(1)).split(',')
            ck(len(meta[k])==19,'literal nineteen '+k)
        for j,pair in enumerate(LATER_ID):
            a=txt.index(f'private def rowsCell{j} :'); b=txt.index('  ]',a)
            rs=tuple(tuple(Q(x.strip('() \r\n')) for x in re.sub(r'\s+','',v).split(','))
                     for v in re.findall(r'!\[([^\]]+)\]',txt[a:b]))
            ck(rs and all(len(w)==7 for w in rs) and int(meta['licenseIndex'][j])<len(rs),'literal row ABI')
            I=int(meta['mask'][j]); c=sub(D(I) if meta['descending'][j]=='true' else A(I),cn(ETA))
            w=tuple(chartrow(p) for p in rs) if meta['mapped'][j]=='true' else rs
            self.entries[pair]=(I,c,CMP[int(meta['comparisonChart'][j])],w,'original19:'+str(j))
    def rawg4(self,t):
        c=key(t,400); rows=np.flatnonzero((self.g4[:,1:7]==c).all(1))
        ck(len(rows)<=1,'literal G4 half-open set')
        if len(rows)>0:
            i=int(rows[0]);return i,tuple(map(int,self.g4[i]))
        return None
    @staticmethod
    def g4planes(row):
        n,*r=row; ck(n==400 and 32<=r[6]<64,'G4 selected mask')
        mid=tuple(Q(2*a+1,800) for a in r[:6])
        return [W]+[min((A(m),D(m),cn(CAP)),key=lambda g:ev(g,mid)) for m in range(1,32)]
    def six(self,m,e,t,extra=()):
        ck(len(t)==6 and all(x>y>0 for x,y in zip(t,t[1:])),'six strictly ordered real exponents')
        parent=self.r5mod['dispatch'](self.five,m,e,t[:5],extra)
        if not parent['retained']:return dict(retained=False,parent=parent)
        L=parent['lambda5']; ck(ev(H5,t)<L<=r5(t),'exact real fifth state')
        d=self.r5mod['mesh'](m,e,extra); l,u=self.r5mod['box'](t,d)
        candidates=[]
        eps=2*e
        def eligible(mask,c):
            return (c>L and c>max(self.r5mod['gates'](u,bits(mask)))
                    and c<min(lo(A(mask),l,u),lo(D(mask),l,u))
                    and c<=lo(T,l,u)
                    and lo(LINE[5],l,u)>=SMALL)
        if t[5]>=G4CUTOFF:
            hit=self.rawg4(t)
            if hit:
                idx,row=hit; mask=row[7]; planes=self.g4planes(row)
                ck(all(Q(v,400)<=x and y<=Q(v+1,400)
                       for v,x,y in zip(row[1:7],l,u)),'G4 original raw box alignment')
                if all(lo(sub(w,b),l,u)>0 for w in (A(mask),D(mask)) for b in planes):
                    c=min(lo(A(mask),l,u),lo(D(mask),l,u))-eps
                    if eligible(mask,c):
                        candidates.append(((729,idx),c,mask,'literal G4'))
        else:
            for j,(mask,M,cmp,src,kind) in self.entries.items():
                # Freeze each proposal and compare to the SAME incoming L,
                # never to the current winner of a loop.
                if (all(lo(g,l,u)>0 for g in src) and lo(sub(M,cmp),l,u)>0
                    and lo(cmp,l,u)>=L):
                    c=lo(M,l,u)-eps
                    if eligible(mask,c):
                        candidates.append((j,c,mask,kind))
        if candidates:
            winner=min(candidates,key=lambda x:(-x[1],x[0]))
            j,c,mask,kind=winner; L6=c; sel=tuple(i+1 for i in bits(mask))
        else:
            winner=None;L6=L;sel=parent['selected']
        ck(L<=L6<=r6(t),'V4 physical cap and six-tent envelope')
        return dict(retained=True,parent=parent,lambda6=L6,winner=winner,
                    selected=sel,installed=tuple(sorted(candidates)),fine_grid=d)
    def seven(self,m,e,t,extra=()):
        ck(len(t)==7 and t[5]>t[6]>0,'seven ordered')
        six=self.six(m,e,t[:6],extra)
        if not six['retained']:return six
        H7=sum(t[:6])+3*t[6]
        return dict(six=six,H7=H7,retained=(H7<six['lambda6']))

def midpoint(lo,u):return tuple((a+b)/2 for a,b in zip(lo,u))

def verify(six,extra_probes=()):
    m=48;e=Q(1,2**(4*m))
    t=tuple(Q(2*x+1,800) for x in six.g4[0,1:7].tolist())
    st=six.six(m,e,t)
    ck(st['retained'] and st['winner'][0]==(729,0) and st['winner'][2]==34,
       'observed G4 row0 actual V4 winner')
    H=(st['lambda6']-sum(t))/3;r=t[-1]
    ck(0<H<r,'physical r/3..r seventh test')
    ck(six.seven(m,e,t+(H/2,))['retained'] and not six.seven(m,e,t+((H+r)/2,))['retained'],
       'exact same lambda6, own seventh straddles')
    print('G4 owner row=0, mask=34, genuine fifth passed; frozen sixth => both directions at seventh')
    done=0
    for j,t in six.examples.items():
        s=six.six(m,e,t)
        ck(s['retained'] and any(x[0]==j for x in s['installed']),('G7 original compact centre',j))
        done+=1
    print('original G7 centres',done,'all execute against actual same-rank5 state')
    # Real overlapping original source pieces: G11 kept for price, G13 unpriced.
    p=tuple(Q(k,100000) for k in (17821,16952,7998,6256,3246,1855))
    work=six.six(m,e,p)
    ck(work['retained'] and [z[0] for z in work['installed']]==[(678,0),(702,0)]
       and work['winner'][0]==(702,0),'literal same-parent 0678.0 then 0702.0 overlap')
    a,b=(r[1] for r in work['installed'])
    ck(ev(six.entries[702,0][1],p)-ev(six.entries[678,0][1],p)==Q(29,20000)
       and b-a>Q(1,1000),'uncharged true action beats priced action under whole-box rounding')
    h7=( (a+b)/2-sum(p) )/3
    q=six.seven(m,e,p+(h7,))
    ck(0<h7<p[5] and a<q['H7']<b and q['retained'],
       'same seventh: removing the unpriced action really rejects this original continuation')
    print('genuine overlap 0678.0/0702.0, same actual lambda5; unpriced 0702.0 wins, seventh changes')
    print('ideal gap = 29/20000; buffered gap >1/1000; both test the same seventh prefix')
    for t in extra_probes:
        s=six.six(m,e,tuple(map(Q,t)))
        if s.get('retained'):
            print('exact probe',','.join(map(str,t)),[label(x[0]) for x in s['installed']],
                  'winner',label(s['winner'][0]) if s['winner'] else 'inherit')
    print('NO_PRICE_OR_FULL_GEOMETRY_REPLAY')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('archive','front','fixtures','rank5','later'):p.add_argument('--'+k,required=True)
    args=p.parse_args()
    r=read_rank5(args.rank5)
    t=Tape6(r['Tape'](args.archive,args.front,args.fixtures),r,Path(args.later).read_bytes())
    verify(t)
