#!/usr/bin/env python3
"""F031 V3.1 canonical data/check/transport module generator (design only).
No Lean execution, no production state changes, no per-index proofs.
The input streams are externally supplied candidate bytes. Never trust
their hash or contents as mathematical proof. The emitted kernel checks
and the original historic proofs supply the proof of exact equality.
"""
import argparse
import hashlib
import json
import struct
from pathlib import Path

N = 1280
W = 128
HISTORY = 99
Q = 1 << 80
TABLE_SHA = '245dee4456df8eb7661ddba899473e251ad73aab9d22bd0d8bebdf2cc7af5fdb'
GROUP = 16

def groups(lo, hi):
    return [(a, min(a+GROUP,hi)) for a in range(lo,hi,GROUP)]

def tname(b): return f'T{b:04d}'
def aname(b): return f'A{b:04d}'
def gname(kind, lo, hi): return f'V31{kind}{lo:04d}_{hi:04d}'
def get_group(b, lo, hi):
    return next((x,y) for x,y in groups(lo,hi) if x <= b < y)
def texpr(b):
    if b < HISTORY: return f'historical99Tiles {b}'
    return tname(b)
def aexpr(b): return aname(b)
def tmodule(b):
    if b < HISTORY: return 'Historical99Assembly'
    return gname('TableData',*get_group(b,HISTORY,N))
def amodule(b): return gname('PrefixData',*get_group(b,0,N))
def imports_for(b, table, prefix, lag=False, following=False):
    s = set()
    if table:
        s.add(tmodule(b))
        if b: s.add(tmodule(b-1))
        if lag and b>=128: s.add(tmodule(b-128))
        if lag and b>128: s.add(tmodule(b-129))
    if prefix:
        s.add(amodule(b))
        if following and b+1<N: s.add(amodule(b+1))
    return s
def prev(b): return 'initial' if b==0 else f'(lookup ({texpr(b-1)}) 127)'
def lag(b): return '#[]' if b<128 else f'({texpr(b-128)})'
def lagtail(b): return 'initial' if b<=128 else f'(lookup ({texpr(b-129)}) 127)'
def plan():
    return {'status':'DESIGN_ONLY','production_allowed':False,
      'history_tiles':99,'table_local_tiles':1181,'prefix_tiles':1280,
      'boundary_equalities':1279,'table_steps':151168,'prefix_steps':163840,
      'table_groups':groups(HISTORY,N),'prefix_groups':groups(0,N),
      'boundary_groups':groups(0,N-1),
      'table_data_schema':'196609 records, four signed 128-bit little-endian integers, ll/lh/hl/hh; include initial indices 0..32768',
      'prefix_data_schema':'163841 records, two signed 128-bit little-endian integers, lo/hi; n=0..163840',
      'local_proof':'ordinary decide +kernel on named local arrays only',
      'selector_identity':'rfl on concrete b; no array copies for binding',
      'range_proof':'NatRange singleton and balanced natRange_join; bounded group interval_cases',
      'no_automatic_compile':True}

def load_stream(path, width, count, expected=None):
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if len(raw)!=count*width*16 or (expected is not None and digest!=expected):
        raise ValueError('bad candidate stream length/hash: '+str(path))
    return [tuple(int.from_bytes(raw[i+j*16:i+(j+1)*16], 'little', signed=True)
                  for j in range(width)) for i in range(0,len(raw),width*16)], digest

class Emitter:
    def __init__(self, out):
        self.out=out
        self.modules=[]
    def emit(self, name, imports, body, targets=()):
        text='\n'.join('import '+s for s in dict.fromkeys(imports))+'\n\n'
        text+='/-! UNCOMPILED F031 V3.1 DESIGN OUTPUT. -/\n'
        text+='open ImbalancedChen\nopen P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast\n'
        text+='open P2OriginalCompactPrimitive2DCheckedRows\nnamespace F031V31\n'
        text+='\n'.join(body)+'\nend F031V31\n'
        text+='\n'.join('#print axioms F031V31.'+x for x in targets)+'\n'
        (self.out/(name+'.lean')).write_text(text,encoding='utf-8')
        self.modules.append({'module':name,'imports':list(dict.fromkeys(imports)),
          'targets':list(targets),'sha256':hashlib.sha256(text.encode()).hexdigest()})
    def data(self, T, A):
        for kind,lo,hi,typ,rows,name in [
                ('TableData',HISTORY,N,'HistoricNode',T,tname),
                ('PrefixData',0,N,'Pair',A,aname)]:
            for l,h in groups(lo,hi):
                body=[]
                for b in range(l,h):
                    x=32769+W*b if kind=='TableData' else W*b
                    z=rows[x:x+(128 if kind=='TableData' else 129)]
                    lit=lambda r: ('⟨'+', '.join(map(str,r))+'⟩') if kind=='TableData' else ('('+', '.join(map(str,r))+')')
                    body += [f'def {name(b)} : Array {typ} := #[', ',\n'.join('  '+lit(r) for r in z),']']
                self.emit(gname(kind,l,h),['CanonicalRangeAssembly'],body)
    def selectors(self):
        # Balanced if dispatch, all leaves are references to the named arrays.
        # Out-of-domain defaults are not used by any accepted bounded theorem.
        def tree(l,h,expr):
            if h-l==1: return expr(l)
            m=(l+h)//2
            return f'(if b < {m} then {tree(l,m,expr)} else {tree(m,h,expr)})'
        im=['Historical99Assembly']+[gname('TableData',l,h) for l,h in groups(HISTORY,N)]
        im += [gname('PrefixData',l,h) for l,h in groups(0,N)]
        self.emit('V31CanonicalSelectors',im,[
          f'def canonicalT (b : ℕ) : Array HistoricNode := if b < 99 then historical99Tiles b else if b < 1280 then {tree(HISTORY,N,texpr)} else #[]',
          f'def canonicalA (b : ℕ) : Array Pair := if b < 1280 then {tree(0,N,aexpr)} else #[]'])
    def raw(self,kind,lo,hi):
        for l,h in groups(lo,hi):
            im=['CanonicalRangeAssembly'];body=[];targets=[]
            for b in range(l,h):
                if kind=='T':
                    im+=sorted(imports_for(b,True,False,lag=True))
                    expr=f'localCheck {b} ({texpr(b)}) ({prev(b)}) ({lag(b)}) ({lagtail(b)})=true'
                elif kind=='A':
                    im+=sorted(imports_for(b,True,True))
                    expr=f'localPrefixCheck {b} ({texpr(b)}) ({prev(b)}) ({aexpr(b)})=true'
                else:
                    im+=sorted(imports_for(b,False,True,following=True))
                    expr=f'({aexpr(b)})[128]?.getD (0,0)=({aexpr(b+1)})[0]?.getD (0,0)'
                n=f'raw{kind}{b:04d}'
                body += [f'theorem {n} : {expr} := by decide +kernel']
                targets.append(n)
            # No selector import in the computational module.
            self.emit(gname('Raw'+kind,l,h),im,body,targets)
    def bound(self,kind,lo,hi,pred):
        ranges=[]
        for l,h in groups(lo,hi):
            name=gname('Bind'+kind,l,h);body=[];targets=[]
            for b in range(l,h):
                raw=f'raw{kind}{b:04d}';n=f'pass{kind}{b:04d}'
                if kind=='T':
                    expr=f'TilePass canonicalT {b}'
                    proof=f'localCheck_bind canonicalT {b} ({texpr(b)}) ({lag(b)}) ({prev(b)}) ({lagtail(b)}) rfl rfl rfl rfl {raw}'
                elif kind=='A':
                    expr=f'PrefixLocalPass canonicalT canonicalA {b}'
                    proof=f'prefixLocal_bind canonicalT canonicalA {b} ({texpr(b)}) ({prev(b)}) ({aexpr(b)}) rfl rfl rfl {raw}'
                else:
                    expr=f'PrefixBoundary canonicalA {b}'
                    proof=f'prefixBoundary_bind canonicalA {b} ({aexpr(b)}) ({aexpr(b+1)}) rfl rfl {raw}'
                body += [f'theorem {n} : {expr} := {proof}']
                targets.append(n)
            gn=f'range{kind}{l:04d}_{h:04d}'
            body += [f'theorem {gn} : NatRange ({pred}) {l} {h} := by','  intro b hlo hhi','  interval_cases b']
            body += [f'  · exact pass{kind}{b:04d}' for b in range(l,h)]
            targets.append(gn)
            self.emit(name,['V31CanonicalSelectors',gname('Raw'+kind,l,h)],body,targets)
            ranges.append((l,h,gn,name))
        return ranges
    def join(self,kind,pred,ranges):
        body=[];targets=[]
        def recur(rs):
            if len(rs)==1:return rs[0][:3]
            mid=len(rs)//2
            l,m,x=recur(rs[:mid]);mm,h,y=recur(rs[mid:])
            if m!=mm:raise ValueError('range gap')
            n=f'join{kind}{l:04d}_{h:04d}'
            body.append(f'theorem {n} : NatRange ({pred}) {l} {h} := natRange_join ({pred}) {l} {m} {h} {x} {y}')
            targets.append(n)
            return l,h,n
        l,h,root=recur(ranges)
        mod='V31Join'+kind
        self.emit(mod,[x[3] for x in ranges],body,targets)
        return root,mod

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plan',action='store_true')
    p.add_argument('--emit-design',action='store_true')
    p.add_argument('--table',type=Path)
    p.add_argument('--prefix',type=Path)
    p.add_argument('--out',type=Path)
    a=p.parse_args()
    if a.plan and not a.emit_design:
        print(json.dumps(plan(),indent=2));return
    if not a.emit_design or not a.table or not a.prefix or not a.out:
        p.error('use --plan or explicitly supply --emit-design --table --prefix --out')
    T,th=load_stream(a.table,4,196609,TABLE_SHA)
    A,ah=load_stream(a.prefix,2,163841)
    if A[0]!=(0,0) or any(T[i]!=(0,0,Q,Q) for i in range(32769)):
        raise ValueError('bad initial data')
    if a.out.exists():raise FileExistsError('refusing to overwrite existing workspace')
    a.out.mkdir(parents=True)
    e=Emitter(a.out);e.data(T,A);e.selectors()
    roots=[]
    for kind,lo,hi,pred in [('T',99,1280,'TilePass canonicalT'),
                            ('A',0,1280,'PrefixLocalPass canonicalT canonicalA'),
                            ('B',0,1279,'PrefixBoundary canonicalA')]:
        e.raw(kind,lo,hi)
        roots.append(e.join(kind,pred,e.bound(kind,lo,hi,pred)))
    (rt,mt),(ra,ma),(rb,mb)=roots
    e.emit('V31CanonicalRoot',[mt,ma,mb],[
      'theorem canonicalHistory : NatRange (HistoricalTile canonicalT) 0 99 := by',
      '  intro b _ hb',
      '  have he : canonicalT b=historical99Tiles b := by simp only [canonicalT,if_pos hb]',
      '  intro k hk',
      '  rw [he]',
      '  exact historical99_all b hb k hk',
      'theorem canonicalZero : prefixTileRead canonicalA 0 0=(0,0) := by decide +kernel',
      'theorem canonicalReaders :',
      '    (∀ i, i ≤ 196608 → lookup tableArray i=tileReader canonicalT i) ∧',
      '    (∀ n, n ≤ 163840 → fastPrimitive n=prefixReader canonicalA n) :=',
      f'  tablePrefix_from_ranges canonicalT canonicalA canonicalHistory {rt} canonicalZero {rb} {ra}'
      ],['canonicalHistory','canonicalZero','canonicalReaders'])
    (a.out/'DESIGN_MANIFEST.json').write_text(json.dumps({
      **plan(),'table_sha256':th,'prefix_sha256':ah,
      'modules':e.modules,'validation':'NOT_RUN'},indent=2)+'\n',encoding='utf-8')
    print('DESIGN ONLY: emitted source drafts, no compilation performed')

if __name__=='__main__': main()
