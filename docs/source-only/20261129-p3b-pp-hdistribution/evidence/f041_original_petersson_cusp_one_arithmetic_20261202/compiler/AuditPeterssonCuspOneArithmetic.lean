import ImbalancedChen.Part3OriginalPeterssonCuspOneArithmetic
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open ImbalancedChen.Part3
open OriginalHolomorphicCuspFilter20261112 OriginalPeterssonCuspOneArithmetic20261112
open OriginalNonzeroCuspOneSource20261102 Gamma0ActualCuspsSourceOnly

#print axioms OriginalSmoothPoissonTail.kloosterman_unit_scaling
#print axioms OriginalSmoothPoissonTail.kloosterman_coprime_scaling
#print axioms OriginalSmoothPoissonTail.frequency_unit_scaling
#print axioms OriginalPeterssonCuspOneArithmetic20261112.bad_modulus
#print axioms OriginalPeterssonCuspOneArithmetic20261112.good_modulus

example (m n : ℤ) : cuspSum 2 4 cuspOneMatrix m n = 0 :=
  bad_modulus (by decide) m n

example (m n : ℤ) : cuspSum 3 2 cuspOneMatrix m n =
    cuspOneMatrixSum 3 2 (show Nat.Coprime 3 2 by decide) m n :=
  good_modulus (by decide) m n

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalSmoothPoissonTail.kloosterman_unit_scaling,
    `ImbalancedChen.Part3.OriginalSmoothPoissonTail.kloosterman_coprime_scaling,
    `ImbalancedChen.Part3.OriginalSmoothPoissonTail.frequency_unit_scaling,
    `ImbalancedChen.Part3.OriginalPeterssonCuspOneArithmetic20261112.bad_modulus,
    `ImbalancedChen.Part3.OriginalPeterssonCuspOneArithmetic20261112.good_modulus]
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
  liftIO <| IO.FS.writeFile "petersson_cusp_one_arithmetic_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"PETERSSON_CUSP_ONE_ARITHMETIC_GRAPH_WRITTEN nodes={nodes.size}"
