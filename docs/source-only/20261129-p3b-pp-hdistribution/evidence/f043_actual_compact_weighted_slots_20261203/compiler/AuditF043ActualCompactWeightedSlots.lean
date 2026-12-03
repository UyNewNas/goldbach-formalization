import ImbalancedChen.P3BActualCompactWeightedSlots
import Lean

#print axioms ImbalancedChen.P5Z.ActualCompactWeightedSlots.eventually_signed_compact_word_box_tensor
#print axioms ImbalancedChen.P5Z.ActualCompactWeightedSlots.indexed_groups
#print axioms ImbalancedChen.P5Z.ActualCompactWeightedSlots.three_group_mode
#print axioms ImbalancedChen.P5Z.ActualCompactWeightedSlots.norm_coefficient_le_one
#print axioms ImbalancedChen.P5Z.ActualCompactWeightedSlots.norm_attached_coefficient_le_one
#print axioms ImbalancedChen.P5Z.ActualCompactWeightedSlots.attached_coefficient_active

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.eventually_signed_compact_word_box_tensor,
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.indexed_groups,
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.three_group_mode,
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.norm_coefficient_le_one,
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.norm_attached_coefficient_le_one,
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.attached_coefficient_active]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.ActualCompactWWordMedium.eventually_actual_compact_word_medium,
    `ImbalancedChen.P5Z.ActualCompactWordFourier.sum_signed_compact_word_box_modes,
    `ImbalancedChen.actualPrimeTupleCoefficient_le_factorial,
    `ImbalancedChen.smallRough_factorization_unique,
    `ImbalancedChen.actualPrimeSlotBox_prod_le_upper,
    `ImbalancedChen.actualPrimeVector_squarefree,
    `ImbalancedChen.actualSmallRosserSupport_squarefree,
    `ImbalancedChen.Part3.MarkedWholeBoxTensor.groupSupport_coprime_target]
  for n in accepted do
    unless (env.find? n).isSome do throwError "Missing frontier {n}"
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
    let typeConstants := ci.type.getUsedConstants
    let proofValueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson proofValueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ proofValueConstants do
      if projectName d && !seen.contains d && !accepted.contains n then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("accepted_frontier", namesJson accepted), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f043_compact_weighted_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_COMPACT_WEIGHTED_GRAPH_WRITTEN nodes={nodes.size}"

