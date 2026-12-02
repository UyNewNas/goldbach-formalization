import ImbalancedChen.Part3OriginalHolomorphicCuspWeil
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open ImbalancedChen.Part3
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open OriginalHolomorphicCuspFilter20261112

#print axioms sum_stdAddChar_mul_eq
#print axioms OriginalHolomorphicCuspFilter20261112.integral_cusp_gate
#print axioms OriginalHolomorphicCuspFilter20261112.cuspSum_eq
#print axioms OriginalHolomorphicCuspFilter20261112.cuspSum_bound
#print axioms OriginalHolomorphicCuspFilter20261112.inverse_swap
#print axioms OriginalHolomorphicCuspFilter20261112.cuspSum_weil_bound
#print axioms OriginalHolomorphicCuspFilter20261112.denominatorWeilBound_summable

example (N : ℕ) [NeZero N] (C : ℕ+) (m n : ℤ) (hm : m ≠ 0) :
    ‖cuspSum N C cuspOneMatrix m n‖ ≤
      (N : ℝ) * (((C : ℕ).divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt (C : ℕ)) :=
  cuspSum_weil_bound N C cuspOneMatrix m n hm

example (m : ℤ) :
    Summable (fun C : ℕ+ =>
      (((C : ℕ).divisors.card : ℝ) * Real.sqrt m.natAbs * Real.sqrt (C : ℕ)) / (C : ℝ)^2) :=
  denominatorWeilBound_summable m

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.sum_stdAddChar_mul_eq,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFilter20261112.integral_cusp_gate,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFilter20261112.cuspSum_eq,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFilter20261112.cuspSum_bound,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFilter20261112.inverse_swap,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFilter20261112.cuspSum_weil_bound,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFilter20261112.denominatorWeilBound_summable]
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
  liftIO <| IO.FS.writeFile "all_cusp_weil_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ALL_CUSP_WEIL_GRAPH_WRITTEN nodes={nodes.size}"
