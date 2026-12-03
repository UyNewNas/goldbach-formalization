import ImbalancedChen.P3BAll16ActualPairedSmoothPP
import Lean

#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_whole_cell_paired_medium_mode_log_saving
#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_paired_smooth_signedPP

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_whole_cell_paired_medium_mode_log_saving,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_paired_smooth_signedPP]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.whole_cell_medium_mode_eq_dyadic,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.modeScalar_norm_le_log_sq,
    `ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_dyadic_factors,
    `ImbalancedChen.P3BActualMediumFamily.exists_actual_medium_family_nonmodulus_licences,
    `ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs,
    `ImbalancedChen.P3BActualSmoothFourierInsertion.exists_signedBlock_fourier_truncation_bound,
    `ImbalancedChen.P3BActualFourierEnvelopeAsymptotic.eventually_signedModeError_le_linear_log_power,
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support,
    `ImbalancedChen.P3BActualSmoothProjectedBudget.eventually_projectedChart_properPower_logAccuracy_for_moduli,
    `ImbalancedChen.P3BActualSmoothProjectedCharts.eventually_primeProductSignedError_eq_projected_heathBrown_charts_for_moduli,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma]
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
  liftIO <| IO.FS.writeFile "f043_actual_all16_paired_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_ALL16_PAIRED_GRAPH_WRITTEN nodes={nodes.size}"

