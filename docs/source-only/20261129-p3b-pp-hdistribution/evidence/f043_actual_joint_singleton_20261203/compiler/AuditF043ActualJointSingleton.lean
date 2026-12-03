import ImbalancedChen.P3BActualJointSingleton
import Lean

#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_joint_highAP_sub_smoothSingleton_logAccuracy
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_original_joint_upper_with_smoothSingleton

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_joint_highAP_sub_smoothSingleton_logAccuracy,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_original_joint_upper_with_smoothSingleton]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_original_joint_upper_centre_and_belowHalf_paid,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointDensity,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSupport,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma,
    `ImbalancedChen.P3ExactCoprimePrimeBV.exact_prime_discrepancy_eq,
    `ImbalancedChen.part3_sum_abs_primeAPError_log_saving,
    `ImbalancedChen.Part3.PrimeProductSmallTrim.eventually_small_trim_log_saving,
    `ImbalancedChen.Part3.eventually_const_mul_log_rpow_le_rpow,
    `ImbalancedChen.sum_reciprocal_totient_subset_le_log,
    `ImbalancedChen.chenPrimeDivisorCount_le_log_center,
    `ImbalancedChen.eventually_powerLog_le_logAccuracy,
    `ImbalancedChen.p5z_eventually_logCube_le_singularNormalization,
    `ImbalancedChen.chenQuotientPrimeAPError,
    `ImbalancedChen.currentChenUpsilon10,
    `ImbalancedChen.currentChenUpsilon11]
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
  liftIO <| IO.FS.writeFile "f043_actual_joint_singleton_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_JOINT_SINGLETON_GRAPH_WRITTEN nodes={nodes.size}"

