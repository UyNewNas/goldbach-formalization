import ImbalancedChen.Part3OriginalHeckeCosetRows
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open ImbalancedChen.Part3
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open OriginalHeckeCosetRows20261112
open scoped MatrixGroups

#print axioms OriginalHeckeCosetRows20261112.covariant_relation
#print axioms OriginalHeckeCosetRows20261112.coset_bijective
#print axioms OriginalHeckeCosetRows20261112.rowEquiv
#print axioms OriginalHeckeCosetRows20261112.zero_row
#print axioms OriginalHeckeCosetRows20261112.exists_zero_iff
#print axioms OriginalHeckeCosetRows20261112.zero_row_unique
#print axioms OriginalHeckeCosetRows20261112.liftEquiv
#print axioms OriginalHeckeCosetRows20261112.lift_gate

example (N : ℕ) : ∃ v : Row N 1, v.val 0 = 0 :=
  (exists_zero_iff (N := N) 1).mpr (show (N : ℤ) ∣ 0 from dvd_zero _)

example (N : ℕ) : (∃ v : Row N cuspOneMatrix, v.val 0 = 0) ↔ N = 1 := by
  rw [exists_zero_iff, show cuspOneMatrix 1 0 = (1 : ℤ) from rfl]
  constructor
  · intro h
    have hn : N ∣ (1 : ℕ) := by exact_mod_cast h
    exact Nat.dvd_one.mp hn
  · rintro rfl
    exact one_dvd _

example (C N : ℕ) [NeZero C] [NeZero N] :
    (liftEquiv C N) ((liftEquiv C N).symm (-1)) = -1 :=
  (liftEquiv C N).apply_symm_apply (-1)

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalHeckeCosetRows20261112.covariant_relation,
    `ImbalancedChen.Part3.OriginalHeckeCosetRows20261112.coset_bijective,
    `ImbalancedChen.Part3.OriginalHeckeCosetRows20261112.rowEquiv,
    `ImbalancedChen.Part3.OriginalHeckeCosetRows20261112.zero_row,
    `ImbalancedChen.Part3.OriginalHeckeCosetRows20261112.exists_zero_iff,
    `ImbalancedChen.Part3.OriginalHeckeCosetRows20261112.zero_row_unique,
    `ImbalancedChen.Part3.OriginalHeckeCosetRows20261112.liftEquiv,
    `ImbalancedChen.Part3.OriginalHeckeCosetRows20261112.lift_gate]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      ((`ImbalancedChen).isPrefixOf env.header.moduleNames[i]! ||
       (`MathlibNt).isPrefixOf env.header.moduleNames[i]!)
  let nameList := fun (ns : Array Name) => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let owner := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!) |>.getD env.header.mainModule
    nodes := nodes.push (Json.mkObj [("name", Json.str n.toString),
      ("module", Json.str owner.toString), ("type_constants", nameList ts),
      ("proof_value_constants", nameList vs)])
    for dep in ts ++ vs do
      if tracked dep && !seen.contains dep then pending := pending.push dep
  liftIO <| IO.FS.writeFile "hecke_coset_rows_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"HECKE_COSET_ROWS_GRAPH_WRITTEN nodes={nodes.size}"
