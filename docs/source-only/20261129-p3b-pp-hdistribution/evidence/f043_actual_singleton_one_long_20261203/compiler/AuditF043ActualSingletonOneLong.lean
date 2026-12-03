import ImbalancedChen.P3BActualSingletonOneLong
import Lean

#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_oneLong_logAccuracy

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_oneLong_logAccuracy]
  let accepted : Array Name := #[
    `ImbalancedChen.Part3.eventually_longSlot_brunRough_logAccuracy,
    `ImbalancedChen.P3BActualTwoLongProfile.selectedLongCoefficient_eq_profile,
    `ImbalancedChen.P3BActualTwoLongProfile.longProfile_intervalVariation_le,
    `ImbalancedChen.P3BActualTwoLongProfile.longRoleScalar_le_log,
    `ImbalancedChen.P3BActualNoMediumShortSupport.remaining_indices_short_of_noMedium,
    `ImbalancedChen.P3BActualNoMediumShortSupport.erasedOccurrenceProduct_positive_le_short,
    `ImbalancedChen.P3BActualHBSelectedOccurrence.blockCoefficient_eq_selectedOccurrence,
    `ImbalancedChen.P5Z.ActualHBMediumRoleSupports.actual_long_role_is_unweighted,
    `ImbalancedChen.P5Z.ActualHBDyadicProductWindow.actual_block_product_window,
    `ImbalancedChen.P5Z.ActualHBDyadicProductWindow.actual_block_six_slot_window,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSingletonSmoothWeight,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSupport,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma,
    `ImbalancedChen.sum_reciprocal_totient_subset_le_log,
    `ImbalancedChen.Part3.finiteProductSignedError_fibres,
    `ImbalancedChen.Part3.originalDyadicWindow_support]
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
  liftIO <| IO.FS.writeFile "f043_actual_singleton_one_long_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_SINGLETON_ONE_LONG_GRAPH_WRITTEN nodes={nodes.size}"

