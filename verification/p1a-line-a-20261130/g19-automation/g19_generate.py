#!/usr/bin/env python3
"""Unified original G19 certificate producer for all 13 cells.

This producer is untrusted mathematically. Generated Lean modules check the
exact literals, shape, ordinal, common denominator and floor identities using
kernel reduction, then invoke shared soundness theorems. Input SHA256 is
retained in manifests; it is provenance, not a Lean JSON parsing theorem.
"""
from pathlib import Path
from fractions import Fraction as Q
import argparse, dataclasses, hashlib, json, math, re, sys
if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)
PREFIX="P2OriginalSaving19"
TARGET=283388722705335806564439
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def q(x):
    x=Q(x); return f"({x.numerator} / {x.denominator} : ℚ)"
def vec(xs): return "!["+", ".join(map(str,xs))+"]"
def arr(xs): return "#[\n  "+",\n  ".join(map(str,xs))+"\n]"
def mat(xs): return "!!["+";\n  ".join(", ".join(q(x) for x in r) for r in xs)+"]"
def scaled(xs):
    xs=list(map(Q,xs));d=math.lcm(*(x.denominator for x in xs))
    ns=[int(x*d) for x in xs]; assert d>0 and all(Q(n,d)==x for n,x in zip(ns,xs))
    return ns,d
def intpoint(xs): a,d=scaled(xs); return f"⟨{vec(a)}, {d}⟩"
def inverse(A):
    n=len(A); B=[list(r)+[Q(i==j) for j in range(n)] for i,r in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n) if B[i][j]); B[j],B[k]=B[k],B[j]
        a=B[j][j];B[j]=[x/a for x in B[j]]
        for i in range(n):
            if i!=j:
                a=B[i][j];B[i]=[x-a*y for x,y in zip(B[i],B[j])]
    return [r[n:] for r in B]
def plu(v):
    A=[[v[j+1][i]-v[0][i] for j in range(8)] for i in range(8)]
    U=[r[:] for r in A];L=[[Q(i==j) for j in range(8)] for i in range(8)];p=list(range(8))
    for j in range(8):
        k=next(i for i in range(j,8) if U[i][j]);U[j],U[k]=U[k],U[j];p[j],p[k]=p[k],p[j];L[j][:j],L[k][:j]=L[k][:j],L[j][:j]
        for i in range(j+1,8):
            a=U[i][j]/U[j][j];L[i][j]=a;U[i]=[x-a*y for x,y in zip(U[i],U[j])]
    return p,L,U,abs(math.prod(U[i][i] for i in range(8)))/math.factorial(8)
@dataclasses.dataclass
class Cell:
    c:int; v:list; rows:list; records:list; sources:dict
    @property
    def nv(self): return len(self.v)
    @property
    def nr(self): return len(self.rows)
    @property
    def name(self): return f"G19AutoCell{self.c:02}"
    @property
    def floors(self): return [int(r["new_floor_Q96"]) for r in self.records]
    @property
    def total(self): return sum(self.floors)
    @classmethod
    def load(cls,root,c):
        assert 0<=c<13
        g=root/f"eighth-third-minorant-extension-20261009-a23-s23_low-{c:02}-cell.witness.json"
        m=root/f"eighth-third-moment-refinement-20261009-a23-low-{c:02}.witness.json"
        G=json.loads(g.read_bytes());M=json.loads(m.read_bytes());v=[list(map(Q,r)) for r in G["vertices"]]
        rows=G["simplices"];records=M["records"]
        assert G["dimension"]==8 and len(v)>0 and all(len(r)==8 for r in v)
        assert len(rows)==len(records)>0
        for i,(r,s) in enumerate(zip(rows,records)):
            assert r["simplex_id"]==s["simplex_id"]==i
            assert len(r["vertex_ids"])==9 and len(set(r["vertex_ids"]))==9 and all(0<=j<len(v) for j in r["vertex_ids"])
            assert len(r["factor_maxima"])==len(r["gap_weighted_means"])==len(s["log_gap_factor_floors_Q80"])==10
            assert int(s["old_floor_Q96"])==int(r["jensen_floor_Q96"])
            assert int(s["new_floor_Q96"])>=0
        return cls(c,v,rows,records,{p.name:{"sha256":sha(p),"bytes":p.stat().st_size} for p in [g,m]})
    def metadata(self):
        return {"cell":self.c,"vertices":self.nv,"rows":self.nr,"q96_total":self.total,
                "sources":self.sources}
    def certificate(self,i):
        r=self.rows[i];m=self.records[i];v=[self.v[j] for j in r["vertex_ids"]]
        p,L,U,volume=plu(v);assert volume==Q(r["physical_volume"])
        cmp=[(1+t[0]+t[3])/2 for t in v];new=[(1+t[1]+t[3]+t[7])/2-Q(1,1000000) for t in v]
        gap=[n-c for n,c in zip(new,cmp)];factors=[[c-sum(t),n-sum(t)]+t for t,c,n in zip(v,cmp,new)]
        w,a=scaled(gap);z=[];d=[]
        for j in range(10):
            ns,den=scaled([1-f[j]/Q(r["factor_maxima"][j]) for f in factors]);assert min(ns)>=0;z.append(arr(ns));d.append(den)
        assert min(w)>=0
        g="⟨"+", ".join([str(i),arr(r["vertex_ids"]),q(r["physical_volume"]),q(r["mean_gap"]),arr(map(q,r["factor_maxima"])),arr(map(q,r["gap_weighted_means"])),q(r["jensen_bound"]),r["jensen_floor_Q96"]])+"⟩"
        return "⟨"+", ".join([g,arr(p),arr(arr(q(x) for x in r) for r in L),arr(arr(q(x) for x in r) for r in U),arr(w),str(a),arr(z),arr(d),arr(m["log_gap_factor_floors_Q80"]),m["new_floor_Q96"]])+"⟩"
def emit(root,name,source):
    p=root/"ImbalancedChen"/(name+".lean");p.parent.mkdir(parents=True,exist_ok=True)
    if not p.exists() or p.read_text()!=source:
        tmp=p.with_suffix(".lean.tmp");tmp.write_text(source);tmp.replace(p)
    return name
def module(name,imports,body):
    return "".join(f"import ImbalancedChen.{n}\n" for n in imports)+f"""
namespace ImbalancedChen.{name}
open {PREFIX}Archive {PREFIX}Original28918 {PREFIX}RowNumerics
open {PREFIX}DirectRowIntegral {PREFIX}RowCertificate
open {PREFIX}CellSoundness {PREFIX}FiniteCheck
open {PREFIX}PackedRowCertificate {PREFIX}SequentialCheck
open {PREFIX}SimplexMoments P2OriginalThirdMinorantLogDictionarySourceOnly
open {PREFIX}SourceMeasure OriginalAscendingThirteenCellOwnership
open OriginalAscendingThirteenLiteralAffineRows
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 1000000
set_option maxHeartbeats 50000000

"""+body+f"\nend ImbalancedChen.{name}\n"
def guard(name,ty,prop,body=None):
    # One kernel-checked Boolean traversal; no per-row tactic boilerplate.
    return f"""theorem {name} (i : {ty}) : {prop} := by
  have h : allFin (fun i : {ty} => decide ({prop})) = true := by decide +kernel
  exact check_sound _ h i
"""
def gen_bank(root,C):
    n,m=C.nv,C.nr;name=C.name+"Bank"
    body=f"""def vertexArray : Array QPoint := {arr(vec(map(q,v)) for v in C.v)}
def rowCodes : Array ℕ := {arr(sum(v*n**k for k,v in enumerate(r["vertex_ids"])) for r in C.rows)}
def scaledArray : Array ScaledPoint := {arr(intpoint(v) for v in C.v)}
def savedArray : Array ℤ := {arr(C.floors)}
def bank (i : Fin {n}) : QPoint := vertexArray[i.val]!
def ids (i : Fin {m}) (k : Fin 9) : Fin {n} :=
  ⟨(rowCodes[i.val]! / {n}^k.val) % {n}, Nat.mod_lt _ (by decide)⟩
def point (i : Fin {n}) : ScaledPoint := scaledArray[i.val]!
def savedQ96 (i : Fin {m}) : ℤ := savedArray[i.val]!
theorem shape : vertexArray.size = {n} ∧ scaledArray.size = {n} ∧
    rowCodes.size = {m} ∧ savedArray.size = {m} := by decide +kernel
"""
    body+=guard("all_physical",f"Fin {n}","PhysicalQ (bank i)")
    body+=guard("point_binding",f"Fin {n}","0 < (point i).den ∧ ∀ k : Fin 8, bank i k = (point i).value k")
    body+="\n#print axioms shape\n#print axioms all_physical\n#print axioms point_binding\n"
    return emit(root,name,module(name,[PREFIX+"SequentialCheck"],body))
def gen_batch(root,C,start,stop,bench=False,lift=None):
    assert 0<=start<stop<=C.nr
    size=stop-start
    name=(f"G19AutoSeqBenchCell{C.c:02}N{size:04}" if bench else C.name+f"Rows{start:04}To{stop-1:04}")
    payload="[\n  "+",\n  ".join(C.certificate(i) for i in range(start,stop))+"\n]"
    body=f"""open {C.name}Bank
def certList : List PackedCertificate := {payload}
theorem shape : certList.length = {size} := by decide +kernel
def raw (i : Fin {size}) : PackedCertificate := certList[i.val]'(by rw [shape]; exact i.isLt)
def cert (i : Fin {size}) : Certificate := decode (raw i)
def index (i : Fin {size}) : Fin {C.nr} := ⟨{start} + i.val, by omega⟩
def rowGuard (k : ℕ) (r : PackedCertificate) : Prop :=
  let ix : Fin {C.nr} := ⟨k % {C.nr}, Nat.mod_lt _ (by decide)⟩
  PackedShape r ∧ Check bank k (ids ix) (decode r) ∧ (decode r).savedQ96 = savedQ96 ix
instance (k : ℕ) (r : PackedCertificate) : Decidable (rowGuard k r) := by
  unfold rowGuard
  infer_instance
theorem sequence_checked : checkSeq (fun k r => decide (rowGuard k r)) {start} certList = true := by
  decide +kernel
theorem row_checked (i : Fin {size}) :
    PackedShape (raw i) ∧ Check bank (index i).val (ids (index i)) (cert i) ∧
      (cert i).savedQ96 = savedQ96 (index i) := by
  let j : Fin certList.length := ⟨i.val, by rw [shape]; exact i.isLt⟩
  have hb := checkSeq_sound (fun k r => decide (rowGuard k r)) certList {start} sequence_checked j
  have hg : rowGuard ({start} + i.val) (raw i) := of_decide_eq_true hb
  have hlt : {start} + i.val < {C.nr} := by omega
  simpa only [rowGuard, Nat.mod_eq_of_lt hlt, index, cert] using hg
#print axioms sequence_checked
"""
    body+=f"""theorem row_data (i : Fin {size}) :
    RowDataChecksFor (fun k => bank (ids (index i) k)) (cert i).geometry :=
  row_data_sound bank (index i).val (ids (index i)) (cert i) (row_checked i).2.1 all_physical
theorem row_floor (i : Fin {size}) :
    (savedQ96 (index i) : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in support (linear (fun k => bank (ids (index i) k)) (row_data i).1)
        (base (fun k => bank (ids (index i) k))), conservativeDensity x := by
  rw [← (row_checked i).2.2]
  exact checked_floor_le_integral bank (index i).val (ids (index i)) (cert i) (row_checked i).2.1 all_physical
"""
    imports=[C.name+"Bank"]
    if lift:
        imports.append(C.name+"LiftBank")
        body+=f"""open {C.name}LiftBank
"""
        body+=guard("lift_checked",f"Fin {size}","0 < (plane (index i)).den ∧ (∀ j : Fin "+str(C.nv)+", dot (plane (index i)) (point j) ≤ height j * ((plane (index i)).den : ℤ) * ((point j).den : ℤ)) ∧ (∀ k : Fin 9, dot (plane (index i)) (point (ids (index i) k)) = height (ids (index i) k) * ((plane (index i)).den : ℤ) * ((point (ids (index i) k)).den : ℤ))")
        body+=f"""theorem all_vertex_lift (i : Fin {size}) (j : Fin {C.nv}) :
    evalQ (plane (index i)).value (bank j) ≤ (height j : ℚ) := by
  rw [show bank j = (point j).value from funext (point_binding j).2]
  exact dot_le_sound _ _ _ (lift_checked i).1 (point_binding j).1 ((lift_checked i).2.1 j)
theorem own_vertex_lift (i : Fin {size}) (k : Fin 9) :
    evalQ (plane (index i)).value (bank (ids (index i) k)) = (height (ids (index i) k) : ℚ) := by
  rw [show bank (ids (index i) k) = (point (ids (index i) k)).value from funext (point_binding _).2]
  exact dot_eq_sound _ _ _ (lift_checked i).1 (point_binding _).1 ((lift_checked i).2.2 k)
#print axioms all_vertex_lift
#print axioms own_vertex_lift
"""
    body+="\n#print axioms shape\n#print axioms row_checked\n#print axioms row_data\n#print axioms row_floor\n"
    return emit(root,name,module(name,imports,body))
def read_gates(path,c):
    s=path.read_text();p=s[s.index("def literalPool"):s.index("def literalIndex")];v=s[s.index("def literalIndex"):s.index("def exportedCoefficients")]
    pool=[[Q(t.strip()) for t in x.split(",")] for x in re.findall(r"!\[([^\[\]]+)\]",p)]
    ids=[[int(t.strip()) for t in x.split(",")] for x in re.findall(r"!\[([^\[\]]+)\]",v)]
    assert len(ids)==13 and len(ids[c])==97 and all(len(a)==9 for a in pool)
    return [pool[i] for i in ids[c]]
def gen_gates(root,C,gate_source):
    name=C.name+"Gates";n=C.nv
    body=f"""open {C.name}Bank
def gateArray : Array ScaledPlane := {arr(intpoint(x) for x in read_gates(gate_source,C.c))}
def gate (i : Fin 97) : ScaledPlane := gateArray[i.val]!
theorem shape : gateArray.size = 97 := by decide +kernel
"""
    body+=guard("gate_binding","Fin 97",f"0 < (gate i).den ∧ ∀ k : Fin 9, (gate i).value k = exportedCoefficients {C.c} i k")
    body+=guard("dot_checked",f"Fin {n}","∀ j : Fin 97, 0 ≤ dot (gate j) (point i)")
    body+=f"""theorem all_closed_gates (i : Fin {n}) (j : Fin 97) :
    0 ≤ evalQ (exportedCoefficients {C.c} j) (bank i) := by
  rw [show exportedCoefficients {C.c} j = (gate j).value from (funext (gate_binding j).2).symm,
    show bank i = (point i).value from funext (point_binding i).2]
  exact dot_nonneg_sound _ _ (gate_binding j).1 (point_binding i).1 (dot_checked i j)
#print axioms shape
#print axioms all_closed_gates
"""
    return emit(root,name,module(name,[C.name+"Bank"],body))
def prepare_lift(C):
    V=[[Q(1)]+v for v in C.v];I=[inverse([V[i] for i in r["vertex_ids"]]) for r in C.rows]
    pts=[scaled(v) for v in C.v]
    for power in [16,24,32,48,64,96,128,256]:
        B=2**power;h=[-B**i for i in range(C.nv)]
        planes=[]
        for r,inv in zip(C.rows,I):
            heights=[h[i] for i in r["vertex_ids"]]
            planes.append([sum(a*b for a,b in zip(row,heights)) for row in inv])
        scale=[scaled(p) for p in planes]
        def dot_ok(ns,d,i):
            v,e=pts[i]
            return ns[0]*e+sum(a*b for a,b in zip(ns[1:],v))<=h[i]*d*e
        if all(dot_ok(ns,d,i) for ns,d in scale for i in range(C.nv)):
            break
    else: raise ValueError(f"cell {C.c}: no common lift passed; isolate for review")
    assert len(set(tuple(p) for p in planes))==C.nr
    for t in range(2,8*C.nr+3):
        x=[t**i for i in range(1,9)]
        values=[sum(a*b for a,b in zip(p,[1]+x)) for p in planes]
        if len(set(values))==C.nr:break
    else:raise ValueError("no common evaluation point")
    return {"B":B,"point":x,"planes":planes,"values":values}
def gen_lift(root,C,L):
    name=C.name+"LiftBank";m=C.nr;n=C.nv
    body=f"""open {C.name}Bank
def planeArray : Array ScaledPlane := {arr(intpoint(x) for x in L["planes"])}
def plane (i : Fin {m}) : ScaledPlane := planeArray[i.val]!
def height (i : Fin {n}) : ℤ := -(({L["B"]} : ℤ)^i.val)
def testPoint : QPoint := {vec(L["point"])}
def testArray : Array ℚ := {arr(q(x) for x in L["values"])}
def testValue (i : Fin {m}) : ℚ := testArray[i.val]!
theorem shape : planeArray.size = {m} ∧ testArray.size = {m} := by decide +kernel
"""
    # Sorted test values avoid quadratic pairwise inequality checks.
    body+=guard("test_binding",f"Fin {m}","evalQ (plane i).value testPoint = testValue i")
    body+=f"""theorem planes_distinct : Function.Injective (fun i : Fin {m} => evalQ (plane i).value testPoint) := by
  have h : ((List.ofFn testValue).mergeSort (fun a b => decide (a ≤ b))).IsChain (· < ·) := by
    decide +kernel
  have hi := injective_of_sorted_values testValue h
  intro i j he
  apply hi
  simpa only [test_binding] using he
#print axioms shape
#print axioms test_binding
#print axioms planes_distinct
"""
    return emit(root,name,module(name,[C.name+"Bank"],body))
# Preserve the verified legacy endpoints, whose largest range count is 274.
# Cell12 has 413 ranges with the production batch size of 16.
ENDPOINT_BALANCED_BATCHES=300

def endpoint_case_leaf(a,b,mod,prefix):
    indent=" "*len(prefix)
    return (prefix+f"let i : Fin {b-a} := ⟨r.val - {a}, by omega⟩\n"
            +indent+f"have he : r = {mod}.index i := by\n"
            +indent+"  apply Fin.ext\n"
            +indent+f"  change r.val = {a} + (r.val - {a})\n"
            +indent+"  omega\n"
            +indent+"rw [he]\n"
            +indent+f"exact h{a} i\n")

def endpoint_cases(batches,prefix="  ",lower="(Nat.zero_le _)",upper="r.isLt"):
    if len(batches)==1:
        a,b,mod=batches[0]
        return (prefix+f"exact rowCaseRange (start := {a}) (size := {b-a}) {mod}.index "
                f"(fun _ => rfl) h{a} r {lower} {upper}\n")
    mid=len(batches)//2
    cut=batches[mid][0]
    child_prefix=" "*len(prefix)+"· "
    return (prefix+f"by_cases hCut{cut} : r.val < {cut}\n"
            +endpoint_cases(batches[:mid],child_prefix,lower,f"hCut{cut}")
            +endpoint_cases(batches[mid:],child_prefix,f"(Nat.le_of_not_lt hCut{cut})",upper))

def gen_endpoint(root,C,batches):
    name=C.name+"Endpoint";m=C.nr;n=C.nv
    body=f"open {C.name}Bank {C.name}Gates {C.name}LiftBank\n"
    balanced=len(batches)>=ENDPOINT_BALANCED_BATCHES
    if balanced:
        body+=f"""private theorem rowCaseRange {{P : Fin {m} → Prop}} {{start size : Nat}}
    (index : Fin size → Fin {m}) (hindex : ∀ i, (index i).val = start + i.val)
    (h : ∀ i, P (index i)) (r : Fin {m})
    (lower : start ≤ r.val) (upper : r.val < start + size) : P r := by
  let i : Fin size := ⟨r.val - start, by omega⟩
  have he : r = index i := by
    apply Fin.ext
    rw [hindex]
    change r.val = start + (r.val - start)
    omega
  rw [he]
  exact h i
"""
    body+=f"private theorem rowCases {{P : Fin {m} → Prop}}\n"
    for a,b,mod in batches: body+=f"    (h{a} : ∀ i : Fin {b-a}, P ({mod}.index i))\n"
    body+=f"    (r : Fin {m}) : P r := by\n"
    # Bound the depth and the local arithmetic context of long dispatches.
    # The earlier endpoint sources keep their exact bytes for receipt reuse.
    if balanced:
        body+=endpoint_cases(batches)
    else:
        for k,(a,b,mod) in enumerate(batches):
            if k<len(batches)-1:
                ind="  "+"  "*max(0,k-1)
                body+=ind+("· " if k else "")+f"by_cases h{a}' : r.val < {b}\n"
                pref="  "+"  "*k+"· "
            else:
                pref=("  "+"  "*(k-1)+"· ") if k else "  "
            body+=endpoint_case_leaf(a,b,mod,pref)
    body+=f"""theorem all_nondegenerate (r : Fin {m}) : (edgeOf (fun k => bank (ids r k))).det ≠ 0 := by
  apply rowCases (r := r)
"""
    for a,b,mod in batches:body+=f"  · exact fun i => ({mod}.row_data i).1\n"
    body+=f"""theorem all_floor (r : Fin {m}) :
    (savedQ96 r : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in support (linear (fun k => bank (ids r k)) (all_nondegenerate r))
        (base (fun k => bank (ids r k))), conservativeDensity x := by
  apply rowCases (r := r)
"""
    for a,b,mod in batches:body+=f"  · exact {mod}.row_floor\n"
    body+=f"""theorem all_lift (r : Fin {m}) : ∀ j : Fin {n},
    evalQ (plane r).value (bank j) ≤ (height j : ℚ) := by
  apply rowCases (r := r)
"""
    for a,b,mod in batches:body+=f"  · exact {mod}.all_vertex_lift\n"
    body+=f"""theorem own_lift (r : Fin {m}) : ∀ k : Fin 9,
    evalQ (plane r).value (bank (ids r k)) = (height (ids r k) : ℚ) := by
  apply rowCases (r := r)
"""
    for a,b,mod in batches:body+=f"  · exact {mod}.own_vertex_lift\n"
    body+=f"""theorem exact_total : (∑ r : Fin {m}, savedQ96 r) = {C.total} := by decide +kernel
theorem endpoint : ({C.total} : ℝ)/(2 : ℝ)^96 ≤ ∫ x in cell ({C.c} : Fin 13), conservativeDensity x := by
  have h := {PREFIX}CellSoundness.original_cell_endpoint {C.c} bank ids all_nondegenerate
    all_closed_gates (fun r => (plane r).value) height testPoint all_lift own_lift planes_distinct savedQ96 all_floor
  rw [exact_total] at h
  exact h
#print axioms exact_total
#print axioms endpoint
"""
    return emit(root,name,module(name,[C.name+"Gates",C.name+"LiftBank"]+[v for _,_,v in batches],body))
def gen_global(root,cells):
    assert [c.c for c in cells]==list(range(13)) and sum(c.total for c in cells)==TARGET
    name="G19AutoFullEndpoint"
    body=f"""def numerator : Fin 13 → ℤ := {vec(c.total for c in cells)}
theorem each_cell (i : Fin 13) : (numerator i : ℝ)/(2 : ℝ)^96 ≤ ∫ x in cell i, conservativeDensity x := by
  fin_cases i
"""
    for C in cells:body+=f"  · exact {C.name}Endpoint.endpoint\n"
    body+=f"""theorem exact_total : (∑ i, numerator i) = {TARGET} := by decide +kernel
theorem original_endpoint_le_selectedSaving : ({TARGET} : ℝ)/(2 : ℝ)^96 ≤ selectedSaving := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 13))) => each_cell i)
  rw [← Finset.sum_div, ← Int.cast_sum, exact_total] at h
  rw [selectedSaving_eq_sum_cells]
  exact h
#print axioms exact_total
#print axioms original_endpoint_le_selectedSaving
"""
    return emit(root,name,module(name,[C.name+"Endpoint" for C in cells],body))
def load_all(root):
    cells=[Cell.load(root,c) for c in range(13)]
    assert sum(c.nr for c in cells)==28918 and sum(c.total for c in cells)==TARGET
    return cells
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--witness-root",type=Path,required=True);p.add_argument("--root",type=Path,required=True)
    p.add_argument("--cells",default="all");p.add_argument("--batch-size",type=int,default=32);p.add_argument("--mode",choices=["audit","bank","rows","full","bench"],default="audit");p.add_argument("--gate-source",type=Path)
    a=p.parse_args();assert a.batch_size>0
    cells=load_all(a.witness_root);sel=cells if a.cells=="all" else [cells[int(c)] for c in a.cells.split(",")]
    print(json.dumps([c.metadata() for c in sel],indent=2))
    if a.mode!="audit":
        for C in sel:
            gen_bank(a.root,C)
            if a.mode=="bench":
                for size in [32,64,128,256]:
                    if size<=C.nr:gen_batch(a.root,C,0,size,bench=True)
            elif a.mode in ["rows","full"]:
                L=None
                if a.mode=="full":
                    assert a.gate_source;gen_gates(a.root,C,a.gate_source);L=prepare_lift(C);gen_lift(a.root,C,L)
                batches=[(i,min(i+a.batch_size,C.nr),gen_batch(a.root,C,i,min(i+a.batch_size,C.nr),lift=L)) for i in range(0,C.nr,a.batch_size)]
                if L:gen_endpoint(a.root,C,batches)
        if a.mode=="full" and len(sel)==13:gen_global(a.root,cells)
