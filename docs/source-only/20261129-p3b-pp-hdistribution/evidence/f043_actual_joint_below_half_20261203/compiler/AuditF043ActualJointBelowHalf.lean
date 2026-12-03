import ImbalancedChen.P3BActualJointBelowHalf
import Lean

#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.jointCentre_eq_active
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.abs_jointCentre_le_power_log
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.eventually_jointCentre_paid
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.eventually_original_joint_upper_centre_paid
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_original_joint_upper_centre_and_belowHalf_paid

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.jointCentre_eq_active,
    `ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.abs_jointCentre_le_power_log,
    `ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.eventually_jointCentre_paid,
    `ImbalancedChen.P5Z.OriginalJointPresievedCentrePayment.eventually_original_joint_upper_centre_paid,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_original_joint_upper_centre_and_belowHalf_paid]
  let accepted : Array Name := #[
    `ImbalancedChen.part3_chenQuotientPrimeAPError_pool_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.original_joint_source_upper,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointAP,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointCentre,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointDensity,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSupport,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma,
    `ImbalancedChen.eventually_powerLog_le_singularNormalization,
    `ImbalancedChen.singularNormalization_lower,
    `ImbalancedChen.chenCentrePrimeAPCount_le_divisorCount,
    `ImbalancedChen.chenPrimeDivisorCount_le_log,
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
  liftIO <| IO.FS.writeFile "f043_actual_joint_below_half_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_JOINT_BELOW_HALF_GRAPH_WRITTEN nodes={nodes.size}"

