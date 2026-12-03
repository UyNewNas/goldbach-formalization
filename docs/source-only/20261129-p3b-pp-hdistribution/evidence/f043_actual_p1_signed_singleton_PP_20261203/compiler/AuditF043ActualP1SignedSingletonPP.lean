import ImbalancedChen.P3BActualP1SignedSingletonPP
import Lean

#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_prime_chart_bank_return
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_p1_signed_smooth_singleton_PP
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_p1_signed_smooth_singleton_above_BV

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_prime_chart_bank_return,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_p1_signed_smooth_singleton_PP,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_p1_signed_smooth_singleton_above_BV]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_marked_chart_bank_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_boundary_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_joint_highAP_sub_smoothSingleton_logAccuracy,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierBlockMass_at_tuple,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierBlockMass_zero_above,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSingletonSmoothWeight,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSupport,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.Part3.ProperPowerLogSaving.eventually_labelledProperPowerResidual_originalChart_logAccuracy,
    `ImbalancedChen.part3_chenQuotientPrimeAPError_pool_log_saving,
    `ImbalancedChen.Part3.primeProductSignedError_eq_vonMangoldt_sub_properPower,
    `ImbalancedChen.Part3.primeProductSignedError_eq_sum_originalDyadicCharts,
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
  liftIO <| IO.FS.writeFile "f043_actual_p1_signed_singleton_PP_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_P1_SIGNED_SINGLETON_PP_GRAPH_WRITTEN nodes={nodes.size}"

