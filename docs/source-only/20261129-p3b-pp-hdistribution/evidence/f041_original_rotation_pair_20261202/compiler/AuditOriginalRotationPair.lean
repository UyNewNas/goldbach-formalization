import ImbalancedChen.Part3ActualPositiveJRotationPair
import Lean

open Complex
open ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b
open ImbalancedChen.Part3.ActualPositiveJRotationPair20261112
open ImbalancedChen.Part3.ActualJLocalOrderHolomorphic20261026a

example {q : ℝ} (hq : 0 < q) :
    4 * (cutPlaneKWithZero 0 (I * (q : ℂ)) +
      cutPlaneKWithZero 0 ((-I) * (q : ℂ))) = (-8) * actualJOrderDerivative 0 q := by
  change 4 * rotated 0 q = _
  simpa only [Complex.ofReal_zero, mul_zero, regular_threshold hq] using regular_rotation hq 0

example {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hb : a < 1 / 2) :
    4 * (cutPlaneKWithZero (2 * (a : ℂ)) (I * (q : ℂ)) +
      cutPlaneKWithZero (2 * (a : ℂ)) ((-I) * (q : ℂ))) =
      complementaryKernel q a := complementary_rotation hq ha hb

#print axioms ImbalancedChen.Part3.GeneralIOrderHolomorphySourceOnly.analyticAt_generalICore_order
#print axioms ImbalancedChen.Part3.ActualCutPlaneKZeroModel20261026b.complexArgumentI_order_analyticAt
#print axioms ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b.cutPlaneKNonintegral_tendsto_order_zero
#print axioms ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b.cutPlaneKWithZero_continuousAt_order_zero
#print axioms ImbalancedChen.Part3.ActualPositiveJRotationPair20261112.regular_rotation
#print axioms ImbalancedChen.Part3.ActualPositiveJRotationPair20261112.regular_threshold
#print axioms ImbalancedChen.Part3.ActualPositiveJRotationPair20261112.complementary_rotation

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.GeneralIOrderHolomorphySourceOnly.analyticAt_generalICore_order,
    `ImbalancedChen.Part3.ActualCutPlaneKZeroModel20261026b.complexArgumentI_order_analyticAt,
    `ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b.cutPlaneKNonintegral_tendsto_order_zero,
    `ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b.cutPlaneKWithZero_continuousAt_order_zero,
    `ImbalancedChen.Part3.ActualPositiveJRotationPair20261112.regular_rotation,
    `ImbalancedChen.Part3.ActualPositiveJRotationPair20261112.regular_threshold,
    `ImbalancedChen.Part3.ActualPositiveJRotationPair20261112.complementary_rotation]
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
  liftIO <| IO.FS.writeFile "original_rotation_pair_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_ROTATION_PAIR_GRAPH_WRITTEN nodes={nodes.size}"
