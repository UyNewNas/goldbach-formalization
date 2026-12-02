import ImbalancedChen.Part3ActualExceptionalLiteralThreshold
import Lean

#print axioms ImbalancedChen.P3ZExceptionalParameter.continuous_tau
#print axioms ImbalancedChen.P3ZExceptionalParameter.tau_nonneg
#print axioms ImbalancedChen.P3ZExceptionalParameter.tau_sq
#print axioms ImbalancedChen.P3ZExceptionalParameter.tau_eq_zero_of_regular
#print axioms ImbalancedChen.P3ZExceptionalParameter.tau_sq_of_exceptional
#print axioms ImbalancedChen.P3ZExceptionalParameter.tau_pos_of_exceptional
#print axioms ImbalancedChen.P3ZExceptionalParameter.tau_eq_zero_iff_regular
#print axioms ImbalancedChen.P3ZExceptionalParameter.spectral_lower_bound_identity
#print axioms ImbalancedChen.P3ZExceptionalParameter.tau_le_seven_thirtyseconds
#print axioms ImbalancedChen.P3ZExceptionalParameter.tau_le_one
#print axioms ImbalancedChen.P3ZExceptionalParameter.exceptional_parameter_bounds
#print axioms ImbalancedChen.P3ZExceptionalParameter.rpow_le_threshold_multiplier
#print axioms ImbalancedChen.P3ZExceptionalParameter.rpow_le_seven_thirtyseconds_threshold
#print axioms ImbalancedChen.P3ZExceptionalParameter.tau_rpow_le_threshold
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.threshold_pos
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.comparisonThreshold_pos
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.threshold_le_comparison
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.comparison_le_four_threshold
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.actual_spectralScale_pos
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.inverse_scale_ratio
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.inverse_scale_ratio_divisor
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.weight_pos
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.weight_ratio_le
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.spectral_weight_ratio_le
#print axioms ImbalancedChen.P3ZExceptionalThresholdGeometry.spectral_tau_weight_le
#print axioms ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202.literal_transform_sq_le_AJ_weights

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.P3ZExceptionalParameter.continuous_tau,
    `ImbalancedChen.P3ZExceptionalParameter.tau_nonneg,
    `ImbalancedChen.P3ZExceptionalParameter.tau_sq,
    `ImbalancedChen.P3ZExceptionalParameter.tau_eq_zero_of_regular,
    `ImbalancedChen.P3ZExceptionalParameter.tau_sq_of_exceptional,
    `ImbalancedChen.P3ZExceptionalParameter.tau_pos_of_exceptional,
    `ImbalancedChen.P3ZExceptionalParameter.tau_eq_zero_iff_regular,
    `ImbalancedChen.P3ZExceptionalParameter.spectral_lower_bound_identity,
    `ImbalancedChen.P3ZExceptionalParameter.tau_le_seven_thirtyseconds,
    `ImbalancedChen.P3ZExceptionalParameter.tau_le_one,
    `ImbalancedChen.P3ZExceptionalParameter.exceptional_parameter_bounds,
    `ImbalancedChen.P3ZExceptionalParameter.rpow_le_threshold_multiplier,
    `ImbalancedChen.P3ZExceptionalParameter.rpow_le_seven_thirtyseconds_threshold,
    `ImbalancedChen.P3ZExceptionalParameter.tau_rpow_le_threshold,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.threshold_pos,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.comparisonThreshold_pos,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.threshold_le_comparison,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.comparison_le_four_threshold,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.actual_spectralScale_pos,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.inverse_scale_ratio,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.inverse_scale_ratio_divisor,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.weight_pos,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.weight_ratio_le,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.spectral_weight_ratio_le,
    `ImbalancedChen.P3ZExceptionalThresholdGeometry.spectral_tau_weight_le,
    `ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202.literal_transform_sq_le_AJ_weights]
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
  liftIO <| IO.FS.writeFile "f041_exceptional_threshold_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_EXCEPTIONAL_THRESHOLD_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
