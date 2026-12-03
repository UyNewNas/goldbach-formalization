import ImbalancedChen.P3BAll16ComputedWFourier
import Lean

#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.modeScalar_norm_le_log_sq
#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_medium_fourier_logAccuracy
#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_W_projected_order_logFifth

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.modeScalar_norm_le_log_sq,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_medium_fourier_logAccuracy,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_W_projected_order_logFifth]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_whole_cell_medium_mode_log_saving,
    `ImbalancedChen.P3BActualFourierLowModeReduction.eventually_signedBlock_of_retained_modes,
    `ImbalancedChen.P3BActualMediumFamily.eventually_occupied_medium_mode_error_eq_atom_sum,
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support,
    `ImbalancedChen.P3BActualSmoothBlockOrders.projectedChartSignedError_le_logFifth_of_blocks,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support]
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
  liftIO <| IO.FS.writeFile "f043_all16_computed_w_fourier_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ALL16_COMPUTED_W_FOURIER_GRAPH_WRITTEN nodes={nodes.size}"

