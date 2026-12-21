#!/usr/bin/env python3
"""F037 V4 raw ranks 1..8/ordinary tail, with exact original 87 eighth affine banks.
The archive verification is one source sample, not a repricing or Lean replay.
"""
from fractions import Fraction as Q
from hashlib import sha1, sha256
from pathlib import Path
from dataclasses import dataclass
from re import findall, search
from collections import Counter
import argparse, json, zipfile

DASH=Q(1,1000000); HALF=Q(1,2); MUCUT=Q(25,128); TOP=Q(153,256)
MINR=Q(53,13824)
REV='9239115d44d4034d5d95ad2101dd9ffba7069631'
SOURCES={
 'P4AOriginalAscendingFourteenAffineSource':'36d9e058f2c0f8ff444413ab298608fd8125a790',
 'P4AOriginalSeed7Unequal15Literal':'c3d6a151ff31089e163564b696831a0da66183c6',
 'P4AOriginalFirstFailureH3Literal':'535c50da36caa41b5b31932a80b75494c6763c6c',
 'P4AOriginalFirstFailureH5H7Literal':'b5de84d59d50b924b77e61e6bf5ddbc0aa3566e7',
 'OriginalDescendingFifteenLiteralAffineRows':'e0677d59c7625a7a0cf14676601c91b52589ae11',
 'OriginalAscendingThirteenLiteralAffineRows':'807fb75d6a3bb630a13b8d1322594da799c20f58',
}
RAW6='5bddf924367433497e45ab061eae1f26c3f4d9067b649e827617aff72f44ee24'
WIT='eighth-history-first-failure-20261009-h3-00-cell.witness.json'
WIT_SHA='5189805ca67d3e4c670bd8055a7809beddf79a3bd970b22a2aaae8bff6a3708b'
GEO='X32c_result.json'
GEO_SHA='1b4b372fb24b0458394d71ab492ade49a0dc4c4946a2b2b7a2fbbc1939534f95'
A8_SHA='36ea6a6947655ee39d1146413b1f954f8350b395c16647dc28d6b22069e05ecc'
RADIAL_SUM_SHA='2560ebffbcf1a0bf7288e8db0d72ce04f25c01f02976101ccdf5886c7391624a'
ARCHIVE_SHA='8f1bdf63e1aa972256b2422f824f3d177617b31bf41b6a2b8cf29b0562647ad1'

def must(ok,msg):
    if not ok: raise ValueError(str(msg))
def git_blob(data):return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def sha(data):return sha256(data).hexdigest()
def obj(data,expected):
    must(sha(data)==expected,('immutable object',expected));return json.loads(data)

def chunk(src,name):
    s=search(r'(?m)^def '+name+r'\s*:',src)
    must(s is not None,('missing literal',name))
    b=s.end();o=src.index('![',b);depth=0
    for i in range(o+1,len(src)):
        c=src[i]
        if c=='[':depth+=1
        if c==']':
            depth-=1
            if depth==0:return src[o:i+1]
    raise ValueError(('unterminated literal',name))
def parse(src,name,width):
    arr=tuple(tuple(Q(s.replace(' ','').strip('()')) for s in r.split(','))
              for r in findall(r'!\[([^\[\]]+)\]',chunk(src,name)))
    must(arr and all(len(r)==width for r in arr),('affine row ABI',name));return arr
def pool(src,n,rows,nom):
    p=parse(src,'literalPool',9);i=parse(src,'literalIndex',rows)
    must(len(i)==n and len(p)==nom,'literal finite type')
    must(all(0<=j<len(p) and j.denominator==1 for c in i for j in c),'literal index integrity')
    return tuple(tuple(p[int(j)] for j in c) for c in i)
def nested(src,name,n,r):
    a=parse(src,name,9)
    must(len(a)==n*r,('raw bank dimensions',name,n,r,len(a)))
    return tuple(a[i*r:(i+1)*r] for i in range(n))

def C(n):return (Q(n),)+(Q(0),)*8
X=tuple((Q(0),)+tuple(Q(i==j) for j in range(8)) for i in range(8))
def add(*a):return tuple(map(sum,zip(C(0),*a)))
def mul(v,a):return tuple(v*x for x in a)
def sub(a,b):return add(a,mul(-1,b))
def bits(b,n=8):return tuple(i for i in range(n) if (b>>i)&1)
def sm(b):return add(*(X[i] for i in bits(b)))
def A(m):return mul(HALF,add(C(1),sm(m)))
def D(m):return sub(C(Q(57,64)),mul(Q(3,2),sm(m)))
def ev(a,t):return a[0]+sum(x*y for x,y in zip(a[1:],t))
def extrema(a,l,u,high=False):
    return a[0]+sum(x*(u[j] if (x>=0)==high else l[j]) for j,x in enumerate(a[1:]))
def allgates(I):
    ids=bits(I)
    return (C(HALF),)+tuple(add(*X[:j],mul(2,X[j])) for j in range(8))+tuple(
        add(sm(I),*(X[k] for k in range(j) if k not in ids),mul(2,X[j]))
        for j in range(8) if j not in ids)
W=sub(C(TOP),mul(Q(3,8),X[2]))
H7=add(sm(63),mul(3,X[6])); END=add(sm(255),mul(3,X[7]))

@dataclass(frozen=True)
class Row:
    label:int
    family:str
    selected:int
    raw:tuple
    cmp:tuple
    rows:tuple
    def point(self,t):return all(ev(a,t)>0 for a in self.rows)
    def owns(self,l,u):return all(extrema(a,l,u)>0 for a in self.rows)

def rowbank(reader):
    data={n:reader(n) for n in SOURCES}
    for n,b in data.items():must(git_blob(b)==SOURCES[n],('literal Git object',n))
    a,s,h,g,d,p=(v.decode('utf-8') for v in data.values())
    b={}
    def batch(f,key,z,mask,raw,cmp):
        for i,r in zip(key,z):
            must(i not in b,'duplicate original GlobalIndex')
            b[i]=Row(i,f,mask,sub(raw,C(DASH)),cmp,r)
    ids=tuple(int(k) for k in parse(a,'originalId',14)[0])
    must(ids==tuple(i for i in range(15) if i!=7),'ascending original IDs')
    batch('ascending14',ids,pool(a,14,96,104),129,A(129),D(6))
    batch('seed7',[7],nested(s,'seed7Rows',1,96),129,A(129),D(6))
    batch('descending15',range(15,30),pool(d,15,96,104),129,D(129),D(6))
    batch('unequal9A',range(30,43),nested(s,'nineRows',13,97),138,A(138),A(9))
    batch('unequal50A',[43],nested(s,'fiftyAscRows',1,95),184,A(184),A(50))
    batch('unequal50D',[44],nested(s,'fiftyDescRows',1,96),134,D(134),D(50))
    batch('ascending13',range(45,58),pool(p,13,97,103),138,A(138),A(9))
    batch('H3',range(58,70),nested(h,'sourceAffineRows',12,99),138,A(138),A(9))
    batch('H5',range(70,77),nested(g,'h5AffineRows',7,100),138,A(138),A(9))
    batch('H7',range(77,87),nested(g,'h7AffineRows',10,101),138,A(138),A(9))
    must(sorted(b)==list(range(87)),'all exact original dictionary slots')
    return tuple(b[j] for j in range(87))

def inside(t):
    return all(Q(0)<x<Q(19,96) for x in t) and all(a>b for a,b in zip(t,t[1:]))
def ninth_or_later(n,t,retained,cap):
    must(n>=9 and len(t)==n,'ordinary tail depth')
    if not retained:return False
    return n%2==0 or sum(t[:-1])+3*t[-1]<cap

class Policy8:
    def __init__(self,six,rows,extra=()):
        self.six=six;self.rows=rows;self.extra=tuple(extra)
        must(tuple(r.label for r in rows)==tuple(range(87)),'actual frozen original bank')
    def eight(self,m,e,t):
        must(len(t)==8 and inside(t),'strict real rank-eight lift')
        a=self.six.seven(m,e,t[:7],self.extra)
        if not a['retained']:return dict(retained=False,seven=a,action=None)
        L=a['six']['lambda6'];old=a['six']['selected']
        grid=self.six.r5mod['mesh'](m,e,self.extra)
        must(grid==a['six']['fine_grid'],'same pre-N grid, first-six state not rebuilt by rank8')
        l,u=self.six.r5mod['box'](t,grid)
        # Closed-box inclusion; t itself belongs to the actual half-open box.
        owners=tuple(r for r in self.rows if r.owns(l,u))
        must(len(owners)<=1,'original Source owner is unique, no pricing-double-action')
        if not owners:
            return dict(retained=True,seven=a,action=None,cap=L,selected=old,box=(l,u))
        o=owners[0]
        must(L<=ev(o.cmp,t),'real λ6 envelope under source, point comparison is a checked invariant, not an activation switch')
        M=extrema(o.raw,l,u)-2*e
        vmin=min(extrema(A(o.selected),l,u),extrema(D(o.selected),l,u))
        Rmax=extrema(o.cmp,l,u,True)
        # Whole-cell truncation; reading these rank-eight endpoints never edits the
        # earlier prefix. Tight clipped strips act as inherited, not absent, even rows.
        good=(extrema(X[7],l,u)>=max(Q(1,2**m),MINR)
              and extrema(H7,l,u,True)<L
              and max(L,Rmax,*(extrema(g,l,u,True) for g in allgates(o.selected)))<M
              and M<vmin and M<extrema(END,l,u))
        if not good:
            return dict(retained=True,seven=a,action=None,cap=L,selected=old,box=(l,u),eligible_owner=o.label)
        margin=vmin-M
        return dict(retained=True,seven=a,action=o,cap=M,selected=tuple(i+1 for i in bits(o.selected)),
                    box=(l,u),vmin=vmin,c=margin,aux=M+min(margin/4,e/4))
    def word_path(self,m,e,t):
        must(inside(t),'strict admissible real lift')
        n=len(t)
        extras=(204800,400,800,*self.extra)
        r5=self.six.r5mod; t5=self.six.five
        if n<=3:
            b,k,v,I=t5.front['front'](m,e,t,extras)
            return (b,v,I)
        if n==4:
            b,k,L,I=t5.front['front'](m,e,t[:3],extras)
            if not b:return (False,L,I)
            row=t5.row4(t)
            if row is not None:
                d=r5['mesh'](m,e,self.extra);lo,hi=r5['box'](t,d)
                _,rl,rh,mask=row
                must(all(Q(a,204800)<=lo[j] and hi[j]<=Q(b,204800)
                         for j,(a,b) in enumerate(zip(rl,rh))),'rank4 actual mesh')
                J=r5['bits'](mask,4); c=r5['boxcap'](lo,hi,J,e)
                if c>L:
                    must(c>max(r5['gates'](hi,J)),'rank4 actual whole-box gate')
                    return (True,c,tuple(i+1 for i in J))
            return (True,L,I)
        if n==5:
            b=r5['dispatch'](t5,m,e,t,self.extra)
            return (b['retained'],b.get('lambda5'),b.get('selected'))
        if n==6:
            b=self.six.six(m,e,t,self.extra)
            return (b['retained'],b.get('lambda6'),b.get('selected'))
        if n==7:
            b=self.six.seven(m,e,t,self.extra)
            s=b.get('six',{})
            return (b['retained'],s.get('lambda6'),s.get('selected'))
        b=self.eight(m,e,t[:8])
        keep=b['retained'];cap=b.get('cap')
        for j in range(9,n+1):
            keep=ninth_or_later(j,t[:j],keep,cap)
        return (keep,cap,b.get('selected'))

def archive_binding(rows,archive,blueprint):
    """Only row IDs and rational affine coefficient identity. No vertex/price replay."""
    def read(z,n):return z.read(next(x for x in z.namelist() if x.endswith('/'+n)))
    sha_zip=sha256()
    with open(archive,'rb') as f:
        for b in iter(lambda:f.read(1<<21),b''):sha_zip.update(b)
    must(sha_zip.hexdigest()==ARCHIVE_SHA,'exact original witness ZIP')
    with zipfile.ZipFile(blueprint) as z:
        geo=obj(read(z,GEO),GEO_SHA)
        a8=obj(read(z,'A8_family_result.json'),A8_SHA)
    gm={a['source']:a for a in a8['cells']}
    must(geo['ledger_sha256']==A8_SHA and len(gm)==86,'exact 86 frozen ordinary and one radial')
    done={}; permutations=[]
    with zipfile.ZipFile(archive) as z:
        cache={}
        def nav(j,n):
            if (j,n) not in cache:cache[j,n]=obj(read(z,j),n)
            return cache[j,n]
        for c in geo['cells']:
            f=c['source'];s=int(c['slot']);mode=c['mode']
            report=f.replace('.witness','')
            g=json.loads(read(z,report))
            hs=g['bindings_sha256']
            if s!=15:
                must(hs[f]==gm[f]['geometry_sha256'],'report bound to original A8 geometry entry')
                must(g['dimension']==8,'eight original physical coordinates')
            else:
                must(sha(read(z,report))==RADIAL_SUM_SHA and hs[f]==geo['radial_sha256'],'radial original seed binding')
            if s==15:
                j='eighth-prefix-method-pilot-20261009-cell-navigation.json'
                navrow=nav(j,hs[j]);k=7
            elif s in (16,17):
                k0=int(g['cell_id'])
                j=('eighth-prefix-family-20261009-navigation.json' if s==16 else
                   'eighth-prefix-family-20261009-descending-navigation.json')
                navrow=next(ch for ch in nav(j,hs[j])['strict_cells'] if int(ch['cell_id'])==k0)
                k=k0 if s==16 else 15+k0
            elif s==18 and mode in ('50A','50D'):
                j=report.replace('.json','-navigation.json')
                navrow=nav(j,hs[j]);k=43 if mode=='50A' else 44
            elif s==18:
                if 'minorant-' in f:
                    j='eighth-unequal-parent-nine-20261009-minorant-navigation.json'
                    navrow=nav(j,hs[j]);k=41
                else:
                    k0=int(search(r'cell-(\d+)\.witness\.json$',f)[1])
                    j='eighth-unequal-parent-nine-20261009-family-navigation.json'
                    navrow=next(ch for ch in nav(j,hs[j])['strict_cells'] if int(ch['cell_id'])==k0)
                    k=30+k0
            elif s==19:
                j=f.replace('-cell.witness.json','-navigation.json')
                k0=int(search(r'-(\d+)-cell\.witness\.json$',f)[1]); k=45+k0
                navrow=nav(j,hs[j])
            elif s==20:
                h,k0=map(int,search(r'-h(\d+)-(\d+)-cell\.witness\.json$',f).groups())
                j='eighth-history-first-failure-20261009-navigation.json'
                g0=next(x for x in nav(j,hs[j])['groups'] if x['separation']==f'H{h}')
                navrow=next(ch for ch in g0['strict_cells'] if int(ch['cell_id'])==k0)
                k={3:58,5:70,7:77}[h]+k0
            else:raise ValueError(('unknown original source',s))
            rr=tuple(tuple(map(Q,a['affine'])) for a in navrow['affine_constraints'])
            must(k not in done,('same immutable atlas owner repeated',k,f))
            if rr!=rows[k].rows:
                must(Counter(rr)==Counter(rows[k].rows),('original nav vs Source affine multiset differs',k,f))
                permutations.append(k)
            if s!=15:
                must(g['selected_mask']==rows[k].selected,('original exact mask',k,f))
            else:
                must(navrow['selected_mask']==rows[k].selected,('original radial exact mask',k,f))
            done[k]=f
    must(set(done)==set(range(87)) and sorted(permutations)==[7,41],
         'all original integration source labels exactly once; only original adopted 7/41 change row ordering')
    print('actual pricing geometry identity: 87 labels, 8491 affine rows; 85 exact ordered, 7 and 41 exact multisets; no repricing')

def original_sample(archive,blueprint):
    using=lambda z,n: z.read(next(x for x in z.namelist() if x.endswith('/'+n)))
    with zipfile.ZipFile(archive) as z: w=obj(using(z,WIT),WIT_SHA)
    with zipfile.ZipFile(blueprint) as z: geo=obj(using(z,GEO),GEO_SHA)
    must(len(geo['cells'])==87 and len(geo['separators'])==3741,'reuse exact frozen X32c evidence')
    c=next(i for i in geo['cells'] if i['source']==WIT)
    must(c['slot']==20 and c['mode']=='9A' and c['history']=='A1','actual H3 source scope')
    ids=w['simplices'][0]['vertex_ids']; vs=tuple(tuple(map(Q,w['vertices'][j])) for j in ids)
    must(len(ids)==9 and len(set(ids))==9 and w['dimension']==8,'first original full-dimensional simplex')
    return tuple(sum(p[i] for p in vs)/9 for i in range(8))

def above_gate(t,cap):return sum(t[:-1])+3*t[-1]<cap

def proof_sample(six,rows,archive,blueprint):
    archive_binding(rows,archive,blueprint)
    pol=Policy8(six,rows);m=48;e=Q(1,2**(4*m))
    t0=original_sample(archive,blueprint)
    d=six.r5mod['mesh'](m,e,());l,u=six.r5mod['box'](t0,d)
    # Put the true archive simplex centre in the interior of its fixed fine cell
    # (changes each coordinate by at most its whole-box width).
    t=tuple((a+b)/2 for a,b in zip(l,u))
    st=pol.eight(m,e,t);o=st['action']
    must(o is not None and o.label==58 and o.selected==138 and st['box']==(l,u),'true H3.00 installed on common box')
    must([r.label for r in rows if r.point(t)]==[58],'unique actual point owner, all 86 other candidates excluded')
    prev=st['seven']['six']; L=prev['lambda6']; M=st['cap']; ideal=ev(o.raw,t); R=ev(o.cmp,t)
    S=sum(t); r=t[7]; H=st['seven']['H7']
    must(H<L<=R<M<ideal<S+3*r and r<L-S,'actual old/seventh + original cap + even formula range')
    must(max(ev(W,t),*(min(ev(A(k),t),ev(D(k),t)) for k in range(1,64)))==R,'genuine 63-mask comparison including W')
    must(all(pol.word_path(m,e,t[:j])[0] for j in range(9)),'through eighth old rank sequence preserved')
    # Passing only after actual bump versus passing only on unsafe unbuffered old source.
    x=((L+M)/2-S)/3; y=((M+ideal)/2-S)/3
    must(0<x<y<r and pol.word_path(m,e,t+(x,))[0] and not above_gate(t+(x,),L),'real rank-nine gain')
    must(not pol.word_path(m,e,t+(y,))[0] and above_gate(t+(y,),ideal),'old pointwise cap strictly differs')
    must(pol.word_path(m,e,t+(x,x/2))[0] and not pol.word_path(m,e,t+(y,y/2))[0],'no rescue at later even rank')
    must(pol.word_path(m,e,t+(x,x/10,x/20))[1:]==(M,(2,4,8)),'selected descriptor never rewritten by descendants')
    # A completely legal real fine-word upper-endpoint licence, not just at
    # the passing point. d is a pre-N denominator; choose a further fixed
    # integer refinement so the ninth is locally all, not just one lift.
    nt=t+(x,); dg=d*1024
    lf,uf=six.r5mod['box'](nt,dg)
    ell=st['aux']; c=st['c']; B=sum(nt[i] for i in (1,3,7))
    U1=(32-39*ell)/34; U2=(Q(57,32)-2*ell)/3; V0=2*ell-1
    Blo=sum(lf[i] for i in (1,3,7));Bhi=sum(uf[i] for i in (1,3,7))
    must(all(lf[j]>uf[j+1] for j in range(8)) and all(l[j]<=lf[j] and uf[j]<=u[j] for j in range(8)),
         'nonempty fine word, same coarse owner throughout')
    # Prefix caps are fixed on this parent box; each earlier odd wall must
    # pass on the whole fine word's first j coordinates, not merely on nt.
    for j in (3,5,7):
        b,v,_=pol.word_path(m,e,nt[:j])
        must(b and sum(uf[:j-1])+3*uf[j-1]<v,('rank past odd ALL',j))
    must(uf[0]<Q(19,96)-256*Q(1,2**m) and sum(uf[:8])+3*uf[8]<M,'rank1 and rank9 ALL')
    fulls=[sum(uf[:j])+2*uf[j] for j in range(9)]
    I={1,3,7}
    comps=[Bhi+sum(uf[k] for k in range(j) if k not in I)+2*uf[j] for j in range(9) if j not in I]
    must(max(fulls+comps)<ell and V0<Blo<=B<=Bhi<min(U1,U2),'actual entire fine word, full and selected licence')
    print('F037_V4_RANK8_REAL_87_SOURCE_BANK',len(rows),'physical_affine_rows',sum(len(r.rows) for r in rows))
    print('actual global owner 58 = H3.00, original G20 / 9A, mask 138, 99 exact strict rows')
    print('same lambda6, H7<L<=R<Mfinite<Mpoint<S8+3r; actual ninth threshold changes both comparisons')
    print('rank9 witness based on archived exact centroid:',','.join(map(str,t0)))
    print('rank9 nonempty ALL confirmed; full+selected upper ends, rank10 inheritance and no resurrection')
    print('RANK8_ORIGINAL_SOURCE_SELECTOR_PASS NO_PRICE_OR_FULL_GEOMETRY_REPLAY NO_LEAN')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ('archive','blueprint','front','fixtures','rank5','rank6','later','source-dir'):p.add_argument('--'+k,required=True)
    ar=p.parse_args()
    src=Path(ar.rank6).read_bytes();must(sha(src)==RAW6,'revision exact rank-six producer')
    s={'__name__':'rank6'};exec(compile(src,ar.rank6,'exec'),s)
    ref=s['read_rank5'](ar.rank5)
    five=ref['Tape'](ar.archive,ar.front,ar.fixtures)
    six=s['Tape6'](five,ref,Path(ar.later).read_bytes())
    proof_sample(six,rowbank(lambda n:(Path(ar.source_dir)/(n+'.lean')).read_bytes()),ar.archive,ar.blueprint)
