import ImbalancedChen.Part3OriginalHeckePoisson
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open UpperHalfPlane ImbalancedChen.Part3
open OriginalHeckePoisson20261112
open OriginalHeckeCuspSeries20261112 OriginalHeckeFourierKernel20261112
open P3Period64NativeReconstructionSourceOnly (e)
open scoped MatrixGroups UpperHalfPlane

#print axioms OriginalHeckePoisson20261112.periodization
#print axioms OriginalHeckePoisson20261112.denominator_modes
#print axioms OriginalHeckePoisson20261112.denominators_sum

example (N m : ℕ) [NeZero N] (C : ℕ+) (w : ℍ) (x : ℝ) :
    HasSum (fun n : ℤ => ((w.im/N : ℝ) : ℂ) *
      transformed N 2 m C n (⟨0, le_rfl, zero_le_one⟩, w) * e ((n:ℝ)*x/N))
      (∑' l : ℤ, kernel 2 0 (Mval m C w) ((x+(l:ℝ)*N)/w.im)) :=
  periodization N 2 m le_rfl C (⟨0, le_rfl, zero_le_one⟩, w) x

example (N m : ℕ) [NeZero N] (hm : 0 < m) (g : SL(2, ℤ)) (w : ℍ) :
    HasSum (fun C : ℕ+ => denominator N 2 m g C (⟨0, le_rfl, zero_le_one⟩, w))
      (series N 2 m g (⟨0, le_rfl, zero_le_one⟩, w)) :=
  denominators_sum N 2 m le_rfl hm g (⟨0, le_rfl, zero_le_one⟩, w)

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalHeckePoisson20261112.periodization,
    `ImbalancedChen.Part3.OriginalHeckePoisson20261112.denominator_modes,
    `ImbalancedChen.Part3.OriginalHeckePoisson20261112.denominators_sum]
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
  liftIO <| IO.FS.writeFile "hecke_poisson_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"HECKE_POISSON_GRAPH_WRITTEN nodes={nodes.size}"
