import ImbalancedChen.P3BAll16ComputedWSmoothPP
import Lean

#print axioms ImbalancedChen.P3BActualSmoothChartPartition.primeProductSignedError_eq_sum_actual_smooth_charts_for_moduli
#print axioms ImbalancedChen.P3BActualSmoothRoughCutoff.eventually_roughMask_preserves_actual_smooth_primeChart_for_moduli
#print axioms ImbalancedChen.P3BActualSmoothProjectedCharts.eventually_primeProductSignedError_eq_projected_heathBrown_charts_for_moduli
#print axioms ImbalancedChen.P3BActualSmoothProjectedBudget.eventually_projectedChart_properPower_logAccuracy_for_moduli
#print axioms ImbalancedChen.P3BActualSmoothProjectedBudget.eventually_actual_smooth_signedPP_logCube_of_projectedOrders_for_moduli
#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_W_actual_smooth_signedPP_logCube

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualSmoothChartPartition.primeProductSignedError_eq_sum_actual_smooth_charts_for_moduli,
    `ImbalancedChen.P3BActualSmoothRoughCutoff.eventually_roughMask_preserves_actual_smooth_primeChart_for_moduli,
    `ImbalancedChen.P3BActualSmoothProjectedCharts.eventually_primeProductSignedError_eq_projected_heathBrown_charts_for_moduli,
    `ImbalancedChen.P3BActualSmoothProjectedBudget.eventually_projectedChart_properPower_logAccuracy_for_moduli,
    `ImbalancedChen.P3BActualSmoothProjectedBudget.eventually_actual_smooth_signedPP_logCube_of_projectedOrders_for_moduli,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_W_actual_smooth_signedPP_logCube]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_W_projected_order_logFifth,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.P3BActualSmoothRoughCutoff.eventually_chartRoughness_lt_active_prime_coordinates,
    `ImbalancedChen.P3BActualSmoothChartPartition.chartWeight_coordinate_lt_twice_scale,
    `ImbalancedChen.Part3.primeProductSignedError_eq_sum_originalDyadicCharts,
    `ImbalancedChen.Part3.primeProductSignedError_eq_heathBrownOrders_sub_properPower,
    `ImbalancedChen.Part3.ProperPowerActualPair.smoothPair_prime_support,
    `ImbalancedChen.Part3.ProperPowerActualPair.smoothPair_effective_geometry,
    `ImbalancedChen.Part3.ProperPowerLogSaving.eventually_labelledProperPowerResidual_originalChart_logAccuracy,
    `ImbalancedChen.Part3.ProperPowerChartSum.originalChartBank_card_le_log]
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
  liftIO <| IO.FS.writeFile "f043_all16_computed_w_smooth_pp_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ALL16_COMPUTED_W_SMOOTH_PP_GRAPH_WRITTEN nodes={nodes.size}"

