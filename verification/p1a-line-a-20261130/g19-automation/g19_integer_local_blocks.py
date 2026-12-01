#!/usr/bin/env python3
"""Benchmark row-local evaluation in a single proof module.

Exact original row and vertex bindings are checked separately from the
arithmetic guards. Every row uses the existing audited soundness theorem.
Benchmark modules do not receive proof-progress credit.
"""
from pathlib import Path
import argparse,json
import g19_generate as G
import g19_verify as V

def generate(root,C,start,stop,benchmark=True):
    assert 0<=start<stop<=C.nr
    n=stop-start
    name=(f"G19IntegerLocalBenchCell{C.c:02}N{n:04}" if benchmark else C.name+f"LocalRows{start:04}To{stop-1:04}")
    body=f"""open {C.name}Bank
open P2OriginalSaving19IntegerRowCheck
def index (i : Fin {n}) : Fin {C.nr} := ⟨{start}+i.val, by omega⟩
"""
    for i in range(start,stop):
        tag=f"r{i:04}"
        ids=C.rows[i]["vertex_ids"]
        local=G.vec(G.vec(G.q(x) for x in C.v[j]) for j in ids)
        body+=f"""
private def {tag} : PackedCertificate := {C.certificate(i)}
private def v{tag} : Fin 9 → QPoint := {local}
private def id{tag} : Fin 9 → Fin {C.nv} := {G.vec(ids)}

private theorem bindIds{tag} : ∀ k : Fin 9, ids ({i} : Fin {C.nr}) k = id{tag} k := by
  decide +kernel

private theorem bindVertices{tag} : (fun k => bank (ids ({i} : Fin {C.nr}) k)) = v{tag} := by
  have h : ∀ k : Fin 9, ∀ j : Fin 8, bank (id{tag} k) j = v{tag} k j := by
    decide +kernel
  funext k j
  rw [bindIds{tag}]
  exact h k j

private theorem bindRecord{tag} :
    BindingCheck {i} (ids ({i} : Fin {C.nr})) (decode {tag}) ∧
    (decode {tag}).savedQ96 = savedQ96 ({i} : Fin {C.nr}) := by
  decide +kernel

private theorem localNumerics{tag} : PackedShape {tag} ∧ LUCheck v{tag} (decode {tag}) ∧
    GeometryCheck v{tag} (decode {tag}).geometry ∧ IntegerMomentCheck v{tag} (decode {tag}) := by
  decide +kernel

private theorem checked{tag} :
    Check bank {i} (ids ({i} : Fin {C.nr})) (decode {tag}) := by
  unfold Check
  rw [bindVertices{tag}]
  exact ⟨bindRecord{tag}.1, localNumerics{tag}.2.1, localNumerics{tag}.2.2.1,
    integer_moment_sound _ _ localNumerics{tag}.2.2.2⟩

private theorem data{tag} : RowDataChecksFor (fun k => bank (ids ({i} : Fin {C.nr}) k))
    (decode {tag}).geometry :=
  row_data_sound bank {i} (ids ({i} : Fin {C.nr})) (decode {tag}) checked{tag} all_physical

private theorem floor{tag} :
    (savedQ96 ({i} : Fin {C.nr}) : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in support (linear (fun k => bank (ids ({i} : Fin {C.nr}) k)) data{tag}.1)
        (base (fun k => bank (ids ({i} : Fin {C.nr}) k))), conservativeDensity x := by
  rw [← bindRecord{tag}.2]
  exact checked_floor_le_integral bank {i} (ids ({i} : Fin {C.nr})) (decode {tag}) checked{tag} all_physical
"""
    body+=f"""
theorem nondegenerate (i : Fin {n}) : (edgeOf (fun k => bank (ids (index i) k))).det ≠ 0 := by
  fin_cases i
"""
    for i in range(start,stop):body+=f"  · exact datar{i:04}.1\n"
    body+=f"""
theorem row_floor (i : Fin {n}) :
    (savedQ96 (index i) : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in support (linear (fun k => bank (ids (index i) k)) (nondegenerate i))
        (base (fun k => bank (ids (index i) k))), conservativeDensity x := by
  fin_cases i
"""
    for i in range(start,stop):body+=f"  · exact floorr{i:04}\n"
    body+="\n#print axioms nondegenerate\n#print axioms row_floor\n"
    return G.emit(root,name,G.module(name,[C.name+"Bank","P2OriginalSaving19IntegerRowCheck"],body))
if __name__=="__main__":
    p=argparse.ArgumentParser()
    for s in ["root","lib","lean-path-file","witness-root"]:p.add_argument("--"+s,type=Path,required=True)
    p.add_argument("--cell",type=int,default=2);p.add_argument("--sizes",default="8,32")
    p.add_argument("--phase-timeout",type=int,default=180);p.add_argument("--worker-memory-mib",type=int,default=20000)
    p.add_argument("--mathlib",default="e4c91783ca8e6a7c693ae624ade32fd22d4e43c1");p.add_argument("--min-free-mib",type=int,default=384)
    p.add_argument("--workers",type=int,default=1)
    a=p.parse_args();a.root=a.root.resolve();c=G.Cell.load(a.witness_root,a.cell);r=V.Runner(a);out={}
    for size in map(int,a.sizes.split(",")):
        n=generate(a.root,c,0,size);rr=r.run(n,False,"integer-local-block-benchmark");out[n]=rr
        V.save(a.root/"g19-validation"/"integer-local-block-bench.json",{"results":out,"proof_credit":0})
        print("LOCAL_BENCH",size,rr["status"],flush=True)
        if rr["status"] not in ["PASS","TIMEOUT_NORMAL","MEMORY_LIMIT_NORMAL","TIMEOUT_KERNEL","MEMORY_LIMIT_KERNEL"]:break
