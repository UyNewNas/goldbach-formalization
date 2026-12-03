from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,re
from math import lcm,gcd
from functools import reduce
ROOT=Path('/workspace/p1a-g16-top16-20261203')
ROOT.mkdir(exist_ok=False)
(ROOT/'src/ImbalancedChen').mkdir(parents=True); (ROOT/'lib/ImbalancedChen').mkdir(parents=True); (ROOT/'evidence').mkdir()
old=Path('/workspace/p1a-g16-cell00-20261203')
oldint=Path('/workspace/p1a-g16-cell00-integral-20261203')
ctx=json.loads((oldint/'CONTEXT.json').read_text())
# Keep original selected context; link objects in a single fresh scratch root so Lean resolves the namespace.
for p in (oldint/'lib/ImbalancedChen').iterdir():
 if p.is_file(): (ROOT/'lib/ImbalancedChen'/p.name).symlink_to(p)
ctx['LEAN_PATH']=[str(ROOT/'lib')]+ctx['LEAN_PATH'][1:]
ctx['base_commit']='e333e811333b37d68eba4c47fe2f7cd5f108e6c6'
(ROOT/'CONTEXT.json').write_text(json.dumps(ctx,indent=2))
src=Path('/workspace/goldbach-research/eighth-prefix-family-20261009-cell-09.witness.json')
raw=src.read_bytes(); assert hashlib.sha256(raw).hexdigest()=='69c59318889b178f40e94f9e4869faa4c01fd91f14b5956fed21622ba0932863'
d=json.loads(raw); assert d['cell_id']==9 and len(d['simplices'])==12089 and d['physical_jacobian']==1
rs=sorted(d['simplices'],key=lambda x:int(x['jensen_floor_Q96']),reverse=True)[:16]
ids=[r['simplex_id'] for r in rs]; vids=sorted({j for r in rs for j in r['vertex_ids']}); vmap={v:i for i,v in enumerate(vids)}
N=len(rs); V=len(vids); total=sum(int(r['jensen_floor_Q96']) for r in rs)
# Reuse arithmetic witness constructor, no parser rewrite or new checker.
p=(old/'generate_cell00.py').read_text(); helpers=p[p.index('def rat(x):'):p.index('records = []')]
exec(helpers)
records=[];certs=[]
for i,r in enumerate(rs):
 records.append('  { simplexId := %d\n    vertexIds := %s\n    physicalVolume := %s\n    meanGap := %s\n    factorMaxima := %s\n    gapWeightedMeans := %s\n    maxBound := %s\n    jensenBound := %s\n    maxFloor := %s\n    jensenFloor := %s }'%(i,arr(str(vmap[x]) for x in r['vertex_ids']),rat(r['physical_volume']),rat(r['mean_gap']),arr(map(rat,r['factor_maxima'])),arr(map(rat,r['gap_weighted_means'])),rat(r['max_bound']),rat(r['jensen_bound']),r['max_floor_Q96'],r['jensen_floor_Q96']))
 v=[[Q(x) for x in d['vertices'][j]] for j in r['vertex_ids']]
 edge=[[v[j+1][i]-v[0][i] for j in range(8)] for i in range(8)]
 perm,L,U=lu(edge)
 certs.append('  { (default : P2OriginalSaving19RowCertificate.Certificate) with\n    geometry := { (default : P2OriginalSaving19Archive.GeometryRow) with\n      physicalVolume := %s }\n    perm := %s\n    lower := %s\n    upper := %s }'%(rat(r['physical_volume']),vec(map(str,perm)),matrix(L),matrix(U)))
orig=(old/'src/ImbalancedChen/P2OriginalSaving16Cell00Numerics.lean').read_text()
mod='P2OriginalSaving16Cell09Top16Numerics'
header=orig[:orig.index('def literalVertices :')].replace('P2OriginalSaving16Cell00Numerics',mod)
header=header[:header.index('/-!')]+'''/-! Exact original G16 cell09, 16 largest saved Q96 floors. Local finite indices
are reindexed only for the selected original IDs; all coordinates, row fields
and formulas are unchanged. No full archive or endpoint is asserted. -/
'''+header[header.index('namespace ImbalancedChen.'):];
bank='def originalRowIds : Fin 16 → Nat := '+vec(map(str,ids))+'\ndef originalVertexIds : Fin '+str(V)+' → Nat := '+vec(map(str,vids))+'\n\n'
bank+='def literalVertices : Array (Array ℚ) := '+arr(arr(map(rat,d['vertices'][j])) for j in vids)+'\n\n'
bank+='def literalRows : Array SimplexRecord := #[\n'+',\n'.join(records)+'\n]\n\n'
mid=orig[orig.index('def literalCell :'):orig.index('def certificate :')].replace('cellId := 0','cellId := 9').replace('Fin 8','Fin 16')
cert='def certificate : Fin 16 → P2OriginalSaving19RowCertificate.Certificate := ![\n'+',\n'.join(certs)+'\n]\n\n'
tail=orig[orig.index('theorem original_lu_checked :'):].replace('Fin 8','Fin 16').replace('13236428172062120',str(total)).replace('vertices.size = 16',f'vertices.size = {V}').replace('simplices.size = 8','simplices.size = 16').replace('P2OriginalSaving16Cell00Numerics',mod)
# Split LU checker into independent cases to avoid large universal kernel reduction.
tail=tail.replace('  decide +kernel\n\n#check original_lu_checked','  intro s\n  fin_cases s <;> decide +kernel\n\n#check original_lu_checked',1)
text=header+bank+mid+cert+tail
(ROOT/'src/ImbalancedChen'/f'{mod}.lean').write_text(text)
# Independent exact original input record (no rewriting the original file).
manifest={'input':str(src),'sha256':hashlib.sha256(raw).hexdigest(),'source_bytes':len(raw),'original_rows':ids,'original_vertices':vids,'local_rows':N,'local_vertices':V,'numerator':str(total),'row_floor_values':[str(r['jensen_floor_Q96']) for r in rs],'source_binding':'literal data externally compared to frozen witness, not kernel JSON equality','source_sha256':hashlib.sha256(text.encode()).hexdigest()}
(ROOT/'evidence/INPUT.json').write_text(json.dumps(manifest,indent=2))
print(json.dumps(manifest),flush=True)
# Generate exact separating walls from original pulling faces, not floating feasibility.
import sympy as S
verts=[list(map(Q,v)) for v in d['vertices']]
def ev(a,p):return a[0]+sum(x*y for x,y in zip(a[1:],p))
def integer(a):
 q=lcm(*(x.denominator for x in a)); v=[int(x*q) for x in a]
 g=reduce(gcd,(abs(x) for x in v))
 return [Q(x//g) for x in v]
facets=[frozenset(f) for f in d['facet_vertices']]
norms=[]
for f in facets:
 # select independent rows incrementally via row-space basis
 M=S.Matrix([[1,*verts[j]] for j in sorted(f)])
 ns=M.nullspace(); assert len(ns)==1
 a=integer([Q(str(x)) for x in ns[0]])
 signs=[ev(a,v) for v in verts]
 if min(signs)<0:a=[-x for x in a];signs=[-x for x in signs]
 assert all(x>=0 for x in signs) and frozenset(j for j,x in enumerate(signs) if x==0)==f
 norms.append(a)
faces={frozenset(f['vertices']):f for f in d['face_ledger']}
def descend(face,row):
 f=faces[face]; pivot=f['pivot']; assert row[0]==pivot
 tail=row[1:]; choices=[frozenset(c) for c in f['facet_sets'] if pivot not in c and set(tail)<=set(c)]
 assert len(choices)==1,(len(choices),row)
 child=choices[0]
 gate=next(a for fs,a in zip(facets,norms) if face & fs==child)
 return pivot,child,tail,gate
def sep(face,ls,rs):
 p,c,l,g=descend(face,ls);pp,h,r,k=descend(face,rs);assert p==pp
 gp=ev(g,verts[p]);kp=ev(k,verts[p]);assert gp>0 and kp>0
 if c==h:
  a=sep(c,l,r);ap=ev(a,verts[p]);a=[gp*x-ap*y for x,y in zip(a,g)]
 else:a=[kp*x-gp*y for x,y in zip(g,k)]
 return integer(a)
walls=[]; witness=[]
for i in range(N):
 for j in range(N):
  if i<j:
   a=sep(frozenset(range(len(verts))),rs[i]['vertex_ids'],rs[j]['vertex_ids'])
   assert all(ev(a,verts[k])<=0 for k in rs[i]['vertex_ids'])
   assert all(ev(a,verts[k])>=0 for k in rs[j]['vertex_ids'])
   w=next(k for k in range(8) if a[k+1]!=0)
  else:a=[Q(0)]*9;w=0
  walls.append(vec(map(rat,a)));witness.append(str(w))
# Use already accepted generic cast and interpolation facts; do not duplicate them.
src0=(oldint/'src/ImbalancedChen/P2OriginalSaving16Cell00Integral.lean').read_text()
modi='P2OriginalSaving16Cell09Top16Integral'
s=src0.replace('P2OriginalSaving16Cell00Numerics',mod).replace('P2OriginalSaving16Cell00Integral',modi)
s=s.replace('import ImbalancedChen.P2OriginalSaving19DirectRowIntegral','import ImbalancedChen.P2OriginalSaving16Cell00Integral')
s=s[:s.index('/-!')]+'''/-! G16 cell09 selected original simplices, using the already accepted
G16 rational-to-real and Jensen suppliers. -/
'''+s[s.index('namespace ImbalancedChen.'):];
s=s.replace('def sourceCell : Cell := .inl 0','def sourceCell : Cell := .inr 5')
s=s.replace('(s : Fin 8)','(s : Fin 16)').replace('∑ s : Fin 8','∑ s : Fin 16').replace('(v : Fin 16)',f'(v : Fin {V})')
s=s.replace('13236428172062120',str(total)).replace('cell00_floor_le_sum_simplex_integrals','selected_floor_le_sum_simplex_integrals')
# Reuse general declarations from accepted module; retain original evalQ definition by abbreviation.
ns0='P2OriginalSaving16Cell00Integral'
a=s.index('/-- The original rational affine evaluation');b=s.index('/-- Same deterministic center',a)
s=s[:a]+f'abbrev evalQ := {ns0}.evalQ\n\n'+s[b:]
a=s.index('theorem evalQ_cast');b=s.index('theorem original_vertex_mem_closure',a)
s=s[:a]+f'export {ns0} (evalQ_cast)\n\n'+s[b:]
a=s.index('theorem gapQ_cast');b=s.index('theorem row_volume_cast',a)
s=s[:a]+f'export {ns0} (gapQ_cast factorsQ_cast gapTotalQ_cast meansQ_cast)\n\n'+s[b:]
# Verify vertex bank in finite individual cases, not full 210-vertex archive.
s=s.replace('0 ≤ evalQ (rows sourceCell k).2 (point literalCell v.val) := by\n  decide +kernel','0 ≤ evalQ (rows sourceCell k).2 (point literalCell v.val) := by\n  intro v\n  fin_cases v <;> decide +kernel')
(ROOT/'src/ImbalancedChen'/f'{modi}.lean').write_text(s)
src1=(oldint/'src/ImbalancedChen/P2OriginalSaving16Cell00OwnedIntegral.lean').read_text()
modo='P2OriginalSaving16Cell09Top16OwnedIntegral'
s=src1.replace('P2OriginalSaving16Cell00Integral',modi).replace('P2OriginalSaving16Cell00Numerics',mod).replace('P2OriginalSaving16Cell00OwnedIntegral',modo)
s=s.replace('import ImbalancedChen.AffinePrimeGates','import ImbalancedChen.P2OriginalSaving16Cell00OwnedIntegral')
s=s[:s.index('/-!')]+'''/-! Only the sixteen selected original cell09 supports. The exact
pair separators are generated by the original pulling-face recursion
and their signs and properness are independently checked in Lean. -/
'''+s[s.index('namespace ImbalancedChen.'):];
s=s.replace('Fin 8','Fin 16') # restore ambient coordinate indices explicitly below
a=s.index('/-- Untrusted integer proposals');b=s.index('theorem rowSupport_eval_nonpos',a)
s=s[:a]+'''def separator (s t : Fin 16) : Fin 9 → ℚ :=
  (#[\n  '''+',\n  '.join(walls)+'''\n] : Array (Fin 9 → ℚ))[s.val * 16 + t.val]!
def witnessIndex (s t : Fin 16) : Fin 8 :=
  (#[ '''+', '.join(witness)+''' ] : Array (Fin 8))[s.val * 16 + t.val]!
theorem original_separator_checks :
    ∀ s t : Fin 16, s < t →
      (∀ k : Fin 9, evalQ (separator s t) (rowVertices s k) ≤ 0) ∧
      (∀ k : Fin 9, 0 ≤ evalQ (separator s t) (rowVertices t k)) ∧
      separator s t (witnessIndex s t).succ ≠ 0 := by
  intro s
  fin_cases s <;> decide +kernel
export P2OriginalSaving16Cell00OwnedIntegral (evalRow_interpolate)

'''+s[b:]
a=s.index('def separatorLinear');b=s.index('theorem original_within_cell_null_overlap',a)
s=s[:a]+'''def separatorLinear (s t : Fin 16) : Point →L[ℝ] ℝ :=
  ∑ j : Fin 8, (separator s t j.succ : ℝ) • ContinuousLinearMap.proj j
theorem separator_eval_eq_affine (s t : Fin 16) (x : Point) :
    evalRow (separator s t) x = (separator s t 0 : ℝ) + separatorLinear s t x := by
  simp [evalRow, P4AOriginalSeed7Unequal15Literal.evalAffine, separatorLinear]
theorem separatorLinear_ne_zero (s t : Fin 16) (hst : s < t) : separatorLinear s t ≠ 0 := by
  intro h
  have hc : (separator s t (witnessIndex s t).succ : ℝ) ≠ 0 := by
    exact_mod_cast (original_separator_checks s t hst).2.2
  apply hc
  have he := congrArg (fun L : Point →L[ℝ] ℝ => L (Pi.single (witnessIndex s t) 1)) h
  simpa [separatorLinear, Pi.single_apply] using he
theorem separator_zero_volume (s t : Fin 16) (hst : s < t) :
    (volume : Measure Point) {x | evalRow (separator s t) x = 0} = 0 := by
  have he : {x : Point | evalRow (separator s t) x = 0} =
      {x | separatorLinear s t x = -(separator s t 0 : ℝ)} := by
    ext x
    simp only [mem_ofPred_eq, separator_eval_eq_affine]
    constructor <;> intro hx <;> linarith
  rw [he]
  exact affinePrimeWall_volume_zero (separatorLinear s t) (separatorLinear_ne_zero s t hst) _
theorem rowSupport_null_overlap_of_lt (s t : Fin 16) (hst : s < t) :
    (volume : Measure Point) (rowSupport s ∩ rowSupport t) = 0 := by
  obtain ⟨hs,ht,_⟩ := original_separator_checks s t hst
  apply measure_mono_null (t := {x : Point | evalRow (separator s t) x = 0})
  · rintro x ⟨hxs, hxt⟩
    exact le_antisymm (rowSupport_eval_nonpos s (separator s t) hs hxs)
      (rowSupport_eval_nonneg t (separator s t) ht hxt)
  · exact separator_zero_volume s t hst

'''+s[b:]
s=s.replace('13236428172062120',str(total)).replace('cell00_floor_le_sum_simplex_integrals','selected_floor_le_sum_simplex_integrals').replace('cell00_floor_le_cell_integral','selected_floor_le_cell_integral').replace('cell00_floor_le_source_integral','selected_floor_le_source_integral')
s=s.replace('original cell00','selected original cell09').replace('original eight','selected sixteen')
(ROOT/'src/ImbalancedChen'/f'{modo}.lean').write_text(s)
print('Generated',N,V,total, 'source files',[(p.name,p.stat().st_size) for p in (ROOT/'src/ImbalancedChen').iterdir()],flush=True)
