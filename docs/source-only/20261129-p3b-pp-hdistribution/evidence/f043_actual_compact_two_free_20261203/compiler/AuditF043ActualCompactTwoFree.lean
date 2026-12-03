import ImbalancedChen.P3BActualNoMediumRetainedModes
import Lean

#print axioms ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_compact_twoFree_retainedMode_logAccuracy
#print axioms ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support
#print axioms ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy
#print axioms ImbalancedChen.P3BSharpTwoLongReserve.eventually_twoLongJointSignedError_logAccuracy_of_mass_exponent
#print axioms ImbalancedChen.P3BSharpTwoLongReserve.eventually_twoLongJointSignedError_logAccuracy

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_compact_twoFree_retainedMode_logAccuracy,
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support,
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy,
    `ImbalancedChen.P3BSharpTwoLongReserve.eventually_twoLongJointSignedError_logAccuracy_of_mass_exponent,
    `ImbalancedChen.P3BSharpTwoLongReserve.eventually_twoLongJointSignedError_logAccuracy]
  let accepted : Array Name := #[
    `ImbalancedChen.P3BSharpTwoLongRough.norm_twoLongJointSignedError_Ioc_rough_le,
    `ImbalancedChen.P3BActualTwoLongFibres.eventually_modeBlockError_eq_twoLongJointSignedError,
    `ImbalancedChen.P3BActualTwoLongMass.occupied_shortPair_joint_mass_le,
    `ImbalancedChen.P3BActualTwoLongMass.eventually_occupied_shortPair_mass_le_power,
    `ImbalancedChen.P3BActualAttachedCoarseCap.activeModuli_geometry,
    `ImbalancedChen.P3BActualNoMediumSelectedSupport.eventually_occupied_noMedium_blockPair_selected_short_support]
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
  liftIO <| IO.FS.writeFile "f043_actual_compact_two_free_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_COMPACT_TWO_FREE_GRAPH_WRITTEN nodes={nodes.size}"

