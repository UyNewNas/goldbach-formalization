import ImbalancedChen.Part3ShiftOneEulerTailSelection
import Lean

#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alpha_sum
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alpha_product
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alpha_difference
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alphaPlus_gt_threeHalves
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alphaMinus_lt_negHalf
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerPower_one
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerPower_mul_inverse
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerPower_eq_rpow
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerPower_hasDerivAt
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.shiftOneJets_of_C2
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerWronskian_hasDerivAt_zero
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerWronskian_constant
#print axioms ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.shiftOneEuler_classification
#print axioms ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.tailDensity_measurable
#print axioms ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.physicalTailMeasure_height_gt_one
#print axioms ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.eulerPower_tail_density
#print axioms ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.eulerPower_tail_memLp_iff
#print axioms ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.alphaMinus_tail_memLp
#print axioms ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.alphaPlus_not_tail_memLp
#print axioms ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.growingCoefficient_zero
#print axioms ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.shiftOneEuler_tail_selection

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alpha_sum,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alpha_product,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alpha_difference,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alphaPlus_gt_threeHalves,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.alphaMinus_lt_negHalf,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerPower_one,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerPower_mul_inverse,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerPower_eq_rpow,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerPower_hasDerivAt,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.shiftOneJets_of_C2,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerWronskian_hasDerivAt_zero,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.eulerWronskian_constant,
    `ImbalancedChen.Part3.ShiftOneEulerClassification20261026b.shiftOneEuler_classification,
    `ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.tailDensity_measurable,
    `ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.physicalTailMeasure_height_gt_one,
    `ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.eulerPower_tail_density,
    `ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.eulerPower_tail_memLp_iff,
    `ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.alphaMinus_tail_memLp,
    `ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.alphaPlus_not_tail_memLp,
    `ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.growingCoefficient_zero,
    `ImbalancedChen.Part3.ShiftOneEulerTailSelection20261026b.shiftOneEuler_tail_selection]
  let projectName := fun n : Name =>
    match env.getModuleIdxFor? n with
    | some idx => (`ImbalancedChen).isPrefixOf env.header.moduleNames[idx]!
    | none => false
  let namesJson := fun ns : Array Name => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing dependency {n}"
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Project declarations recursively expanded with separate type and proof-value edges; external declarations remain recorded boundary leaves. Kernel replay covers the new modules; imported suppliers retain their prior receipts."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_original_shift_one_euler_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_SHIFT_ONE_EULER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
