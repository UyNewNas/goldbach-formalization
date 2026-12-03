import ImbalancedChen.P3BActualSingletonMeshFourier
import Lean

#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_oneLong_polylog_logAccuracy
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_twoLong_polylog_logAccuracy
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_noMedium_polylog_logAccuracy
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_medium_polylog_nonmodulus_licences
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_all16_medium_polylog_log_saving
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_medium_whole_mesh_polylog_log_saving
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierProfile_contDiff
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierProfile_compact
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierProfile_at_tuple
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierProfile_truncation_budget
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierBlockMass_at_tuple
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierBlockMass_zero_above
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.finiteProductSignedError_singleton_eq_fourier_integral
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_block_fourier_log_saving
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_marked_whole_mesh_fourier_log_saving

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_oneLong_polylog_logAccuracy,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_twoLong_polylog_logAccuracy,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_noMedium_polylog_logAccuracy,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_medium_polylog_nonmodulus_licences,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_all16_medium_polylog_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_medium_whole_mesh_polylog_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierProfile_contDiff,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierProfile_compact,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierProfile_at_tuple,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierProfile_truncation_budget,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierBlockMass_at_tuple,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierBlockMass_zero_above,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.finiteProductSignedError_singleton_eq_fourier_integral,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_block_fourier_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_marked_whole_mesh_fourier_log_saving]
  let accepted : Array Name := #[
    `ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.certified_wholeCells_partition_signed_error,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSingletonSmoothWeight,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSupport,
    `ImbalancedChen.P4B.exists_smoothTransition_global_derivative_bound,
    `ImbalancedChen.P3BActualSmoothReciprocalLogChart.reciprocalLogFactor_eq_inv,
    `ImbalancedChen.P3BSignedDivisorMomentBudget.finiteProductSignedError_le_divisor_moments,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_medium_eq_atom_sum,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.nativeMask,
    `ImbalancedChen.Certificates.PairedV2.FullMask.P1E0E1.pairRegion]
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
  liftIO <| IO.FS.writeFile "f043_actual_singleton_mesh_fourier_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_SINGLETON_MESH_FOURIER_GRAPH_WRITTEN nodes={nodes.size}"

