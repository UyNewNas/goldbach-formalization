#!/usr/bin/env python3
"""Production candidate: exact row-local G19 checker with bounded data blocks.
The existing audited Lean soundness theorems remain the only analytic providers.
The generator, scheduling and storage estimate do not constitute proof evidence.
"""
from pathlib import Path
import dataclasses,json,math,re,shutil
import g19_generate as G
import g19_integer_local_blocks as L

@dataclasses.dataclass
class ProductionCell(G.Cell):
    @property
    def name(self):return f"G19ProdCell{self.c:02}"

def load_all(root):
    return [ProductionCell(c.c,c.v,c.rows,c.records,c.sources) for c in G.load_all(root)]

def table(prefix,ty,values,index,chunk=32,*,split_shape=False,shape_comment=None):
    # Each row lookup reduces only one bounded literal block.
    chunks=[values[i:i+chunk] for i in range(0,len(values),chunk)]
    body=""
    for j,values0 in enumerate(chunks):
        body+=f"private def {prefix}Block{j} : Array ({ty}) := {G.arr(values0)}\n"
    body+=f"def {prefix} (i : Fin {index}) : {ty} :=\n  match i.val / {chunk} with\n"
    for j in range(len(chunks)):body+=f"  | {j} => {prefix}Block{j}[i.val % {chunk}]!\n"
    body+="  | _ => default\n"
    # Dimension guard covers every actual stored block. Row certificate
    # guards independently bind every original index, vertex order and floor.
    shape=" ∧ ".join(f"{prefix}Block{j}.size = {len(xs)}" for j,xs in enumerate(chunks))
    body+=f"theorem {prefix}Shape : {shape} := by"
    if split_shape and len(chunks)>1:
        goals=", ".join(["?_"]*len(chunks))
        body+="\n"
        if shape_comment:
            body+=f"  -- {shape_comment}\n"
        body+="  set_option maxRecDepth 4096 in\n"
        body+=f"    refine ⟨{goals}⟩ <;> decide +kernel\n"
    else:
        body+=" decide +kernel\n"
    body+=f"#print axioms {prefix}Shape\n"
    return body

def gen_bank(root,C):
    n,m=C.nv,C.nr;name=C.name+"Bank"
    body=f"""def vertexArray : Array QPoint := {G.arr(G.vec(map(G.q,v)) for v in C.v)}
def scaledArray : Array ScaledPoint := {G.arr(G.intpoint(v) for v in C.v)}
def bank (i : Fin {n}) : QPoint := vertexArray[i.val]!
def point (i : Fin {n}) : ScaledPoint := scaledArray[i.val]!
theorem shape : vertexArray.size = {n} ∧ scaledArray.size = {n} := by decide +kernel
"""
    # Retain the exact checked source previously emitted by the local bank
    # patch, so its receipts and all downstream row receipts can be replayed.
    shape_options = (
        {"split_shape": True, "shape_comment": "G19_SHAPE_SPLIT"}
        if m > 2048 else {}
    )
    row_codes = [sum(v*n**k for k,v in enumerate(r["vertex_ids"])) for r in C.rows]
    body+=table("rowCode","ℕ",row_codes,m,**shape_options)
    body+=table("savedQ96","ℤ",C.floors,m,**shape_options)
    body+=f"""def ids (i : Fin {m}) (k : Fin 9) : Fin {n} :=
  ⟨(rowCode i / {n}^k.val) % {n}, Nat.mod_lt _ (by decide)⟩
"""
    body+=G.guard("all_physical",f"Fin {n}","PhysicalQ (bank i)")
    body+=G.guard("point_binding",f"Fin {n}","0 < (point i).den ∧ ∀ k : Fin 8, bank i k = (point i).value k")
    body+="\n#print axioms shape\n#print axioms all_physical\n#print axioms point_binding\n"
    return G.emit(root,name,G.module(name,[G.PREFIX+"SequentialCheck"],body))

gen_gates=G.gen_gates
prepare_lift=G.prepare_lift

# Keep the generated source of the already accepted small lift banks stable.
LIFT_UNCHUNKED_ROWS=2048
LIFT_GUARD_CHUNK=64

LIFT_RANGE_SOUND="""private theorem lift_range_sound {n start size : Nat} {P : Fin n → Prop}
    (hsize : start + size ≤ n)
    (h : ∀ j : Fin size, P ⟨start + j.val, by omega⟩)
    (i : Fin n) (hlo : start ≤ i.val) (hhi : i.val < start + size) : P i := by
  let j : Fin size := ⟨i.val - start, by omega⟩
  have hindex : (⟨start + j.val, by omega⟩ : Fin n) = i := by
    apply Fin.ext
    change start + (i.val - start) = i.val
    omega
  exact hindex ▸ h j
"""

def lift_guard(name,n,prop):
    # Keep each decidable traversal small, then cover the full Fin domain
    # with interval proofs. The final short interval includes the last row.
    intervals=[(start,min(start+LIFT_GUARD_CHUNK,n)) for start in range(0,n,LIFT_GUARD_CHUNK)]
    pred=f"(fun i : Fin {n} => {prop})"
    body=""
    for start,stop in intervals:
        check=G.guard(f"{name}Chunk{start}",f"Fin {stop-start}",
                      f"{pred} ⟨{start} + i.val, by omega⟩")
        body+="private "+check

    def dispatch(lo,hi,indent):
        if hi-lo==1:
            start,stop=intervals[lo]
            return (f"{indent}exact lift_range_sound (P := {pred}) (start := {start}) "
                    f"(size := {stop-start}) (by decide) {name}Chunk{start} i (by omega) (by omega)\n")
        mid=(lo+hi)//2
        text=f"{indent}by_cases hCut{mid} : i.val < {intervals[mid][0]}\n"
        for a,b in ((lo,mid),(mid,hi)):
            branch=dispatch(a,b,indent+"  ")
            text+=indent+"· "+branch[len(indent)+2:]
        return text

    return body+f"theorem {name} (i : Fin {n}) : {prop} := by\n"+dispatch(0,len(intervals),"  ")

def lift_rank_checks(m):
    body=LIFT_RANGE_SOUND
    body+=lift_guard("rank_inverse",m,"rowAtRank (rank i) = i")
    # Both evaluations have the same positive test-point denominator.
    # Compare their integer dot products by cross multiplication.
    body+=f"""private def rankOrder (i : Fin {m-1}) : Prop :=
  let a := plane (rowAtRank i.castSucc)
  let b := plane (rowAtRank i.succ)
  0 < a.den ∧ 0 < b.den ∧
    dot a scaledTestPoint * (b.den : ℤ) < dot b scaledTestPoint * (a.den : ℤ)
private instance (i : Fin {m-1}) : Decidable (rankOrder i) := by
  unfold rankOrder
  infer_instance
"""
    body+=lift_guard("rank_order",m-1,"rankOrder i")
    body+=f"""theorem test_binding (i : Fin {m}) : evalQ (plane i).value testPoint = testValue i := rfl
theorem rank_adjacent (i : Fin {m-1}) : testValue (rowAtRank i.castSucc) < testValue (rowAtRank i.succ) := by
  let a := plane (rowAtRank i.castSucc)
  let b := plane (rowAtRank i.succ)
  have h := rank_order i
  change 0 < a.den ∧ 0 < b.den ∧
    dot a scaledTestPoint * (b.den : ℤ) < dot b scaledTestPoint * (a.den : ℤ) at h
  have ha : (0 : ℚ) < a.den := by exact_mod_cast h.1
  have hb : (0 : ℚ) < b.den := by exact_mod_cast h.2.1
  have hp : 0 < scaledTestPoint.den := by decide +kernel
  have hpQ : (0 : ℚ) < scaledTestPoint.den := by exact_mod_cast hp
  change evalQ a.value scaledTestPoint.value < evalQ b.value scaledTestPoint.value
  rw [eval_eq_dot a scaledTestPoint h.1 hp, eval_eq_dot b scaledTestPoint h.2.1 hp]
  have hQ : (dot a scaledTestPoint : ℚ) * (b.den : ℚ) <
      (dot b scaledTestPoint : ℚ) * (a.den : ℚ) := by exact_mod_cast h.2.2
  apply (div_lt_div_iff₀ (mul_pos ha hpQ) (mul_pos hb hpQ)).2
  simpa only [mul_assoc] using mul_lt_mul_of_pos_right hQ hpQ
#print axioms rank_order
"""
    return body

def gen_lift(root,C,Lift):
    name=C.name+"LiftBank";m,n=C.nr,C.nv
    large=m>LIFT_UNCHUNKED_ROWS
    body=f"open {C.name}Bank\n"
    body+=table("plane","ScaledPlane",[G.intpoint(x) for x in Lift["planes"]],m,split_shape=large)
    if not large:
        body+=table("testValue","ℚ",[G.q(x) for x in Lift["values"]],m)
    body+=f"def height (i : Fin {n}) : ℤ := -(({Lift['B']} : ℤ)^i.val)\n"
    if large:
        body+=f"""private def scaledTestPoint : ScaledPoint := {G.intpoint(Lift['point'])}
def testPoint : QPoint := scaledTestPoint.value
def testValue (i : Fin {m}) : ℚ := evalQ (plane i).value testPoint
"""
    else:
        body+=f"def testPoint : QPoint := {G.vec(Lift['point'])}\n"
    # A sorting permutation is only a candidate. Check the inverse and
    # every adjacent strict comparison in the kernel, without mergeSort.
    order=sorted(range(m),key=lambda i:Lift["values"][i])
    ranks=[0]*m
    for k,i in enumerate(order):ranks[i]=k
    body+=table("rank","Fin "+str(m),ranks,m,split_shape=large)
    body+=table("rowAtRank","Fin "+str(m),order,m,split_shape=large)
    if large:
        body+=lift_rank_checks(m)
    else:
        body+=G.guard("test_binding",f"Fin {m}","evalQ (plane i).value testPoint = testValue i")
        body+=G.guard("rank_inverse",f"Fin {m}","rowAtRank (rank i) = i")
        body+=G.guard("rank_adjacent",f"Fin {m-1}","testValue (rowAtRank i.castSucc) < testValue (rowAtRank i.succ)")
    body+=f"""theorem planes_distinct : Function.Injective (fun i : Fin {m} => evalQ (plane i).value testPoint) := by
  have hi := P2OriginalSaving19RankSound.injective_of_sorted_rank testValue rank rowAtRank rank_inverse rank_adjacent
  intro i j he
  apply hi
  simpa only [test_binding] using he
#print axioms test_binding
#print axioms rank_inverse
#print axioms rank_adjacent
#print axioms planes_distinct
"""
    return G.emit(root,name,G.module(name,[C.name+"Bank","P2OriginalSaving19RankSound"],body))

def gen_batch(root,C,start,stop,bench=False,lift=None):
    # Reuse byte-for-byte the verified integer local row proof construction.
    # New production names isolate receipts from the old benchmarks.
    old=L.generate(root,C,start,stop,benchmark=False)
    p=root/"ImbalancedChen"/(old+".lean")
    s=p.read_text()
    if bench:
        name=f"G19ProdBenchCell{C.c:02}N{stop-start:04}"
        s=s.replace(old,name)
        p.unlink()
    else:name=old
    if lift is not None:
        s=f"import ImbalancedChen.{C.name}LiftBank\n"+s
        marker=f"\nend ImbalancedChen.{name}\n"
        assert s.endswith(marker)
        body=f"\nopen {C.name}LiftBank\n"
        for r in range(start,stop):
            tag=f"r{r:04}"
            body+=f"""
private def lift{tag} : ScaledPlane := {G.intpoint(lift["planes"][r])}
private theorem planeValue{tag} : (plane ({r} : Fin {C.nr})).value = lift{tag}.value := by
  have h : ∀ k : Fin 9, (plane ({r} : Fin {C.nr})).value k = lift{tag}.value k := by
    decide +kernel
  exact funext h
private theorem liftNumerics{tag} :
    0 < lift{tag}.den ∧
    (∀ j : Fin {C.nv}, dot lift{tag} (point j) ≤ height j * (lift{tag}.den : ℤ) * ((point j).den : ℤ)) ∧
    (∀ k : Fin 9, dot lift{tag} (point (id{tag} k)) =
       height (id{tag} k) * (lift{tag}.den : ℤ) * ((point (id{tag} k)).den : ℤ)) := by
  decide +kernel
private theorem allLift{tag} (j : Fin {C.nv}) :
    evalQ (plane ({r} : Fin {C.nr})).value (bank j) ≤ (height j : ℚ) := by
  rw [planeValue{tag}, show bank j = (point j).value from funext (point_binding j).2]
  exact dot_le_sound _ _ _ liftNumerics{tag}.1 (point_binding j).1 (liftNumerics{tag}.2.1 j)
private theorem ownLift{tag} (k : Fin 9) :
    evalQ (plane ({r} : Fin {C.nr})).value (bank (ids ({r} : Fin {C.nr}) k)) =
      (height (ids ({r} : Fin {C.nr}) k) : ℚ) := by
  rw [planeValue{tag}, bindIds{tag} k,
    show bank (id{tag} k) = (point (id{tag} k)).value from funext (point_binding _).2]
  exact dot_eq_sound _ _ _ liftNumerics{tag}.1 (point_binding _).1 (liftNumerics{tag}.2.2 k)
"""
        body+=f"""
theorem all_vertex_lift (i : Fin {stop-start}) (j : Fin {C.nv}) :
    evalQ (plane (index i)).value (bank j) ≤ (height j : ℚ) := by
  fin_cases i
"""
        for r in range(start,stop):body+=f"  · exact allLiftr{r:04} j\n"
        body+=f"""
theorem own_vertex_lift (i : Fin {stop-start}) (k : Fin 9) :
    evalQ (plane (index i)).value (bank (ids (index i) k)) = (height (ids (index i) k) : ℚ) := by
  fin_cases i
"""
        for r in range(start,stop):body+=f"  · exact ownLiftr{r:04} k\n"
        body+="\n#print axioms all_vertex_lift\n#print axioms own_vertex_lift\n"
        s=s[:-len(marker)]+body+marker
    return G.emit(root,name,s)

def gen_endpoint(root,C,batches):
    # Original generated rowCases aggregation consumes the determinant
    # projection directly, avoiding reconstruction of the full certificate.
    name=G.gen_endpoint(root,C,batches)
    p=root/"ImbalancedChen"/(name+".lean");s=p.read_text()
    s,n=re.subn(r"exact fun i => \((\w+)\.row_data i\)\.1",r"exact \1.nondegenerate",s)
    assert n==len(batches)
    return G.emit(root,name,s)

def gen_global(root,cells):
    old=G.gen_global(root,cells);p=root/"ImbalancedChen"/(old+".lean")
    s=p.read_text().replace(old,"G19ProdFullEndpoint")
    p.unlink()
    return G.emit(root,"G19ProdFullEndpoint",s)

def disk_preflight(a,cells):
    # Observed 32-row integer-local object, not a guarantee of future size.
    sample=11799616
    bytes_per_row=sample/32
    missing=sum(c.nr for c in cells)
    row_estimate=math.ceil(missing*bytes_per_row)
    # Additional space for original lift/bank data, source, logs and
    # concurrent temporary outputs; conservative screening only.
    needed=math.ceil(1.35*row_estimate)+(a.min_free_mib+128)*1024**2
    free=shutil.disk_usage(a.lib).free
    info={"rows_requested":missing,"reference_32_row_object_bytes":sample,
          "row_object_estimate_bytes":row_estimate,"screening_requirement_bytes":needed,
          "free_bytes":free,"pass":free>=needed,
          "note":"Estimate based on accepted 32-row object; lift objects and future proof sizes may differ. Does not delete any proof artifacts."}
    print("DISK_PREFLIGHT",json.dumps(info),flush=True)
    return info
