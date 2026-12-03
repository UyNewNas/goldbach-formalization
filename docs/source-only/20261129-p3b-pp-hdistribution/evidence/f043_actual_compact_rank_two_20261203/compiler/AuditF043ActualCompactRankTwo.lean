import ImbalancedChen.P3BActualCompactRankTwoMedium
import Lean

#print axioms ImbalancedChen.P5Z.ActualCompactRankTwo.rankTwoModuli_subset
#print axioms ImbalancedChen.P5Z.ActualCompactRankTwo.attachedPrime_active
#print axioms ImbalancedChen.P5Z.ActualCompactRankTwo.rankTwo_signed_eq_squarefree_tensor
#print axioms ImbalancedChen.P5Z.ActualCompactRankTwo.eventually_compact_rankTwo_occupied_retained_modes
#print axioms ImbalancedChen.P5Z.ActualCompactRankTwo.eventually_compact_rankTwo_smooth_signedPP

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.ActualCompactRankTwo.rankTwoModuli_subset,
    `ImbalancedChen.P5Z.ActualCompactRankTwo.attachedPrime_active,
    `ImbalancedChen.P5Z.ActualCompactRankTwo.rankTwo_signed_eq_squarefree_tensor,
    `ImbalancedChen.P5Z.ActualCompactRankTwo.eventually_compact_rankTwo_occupied_retained_modes,
    `ImbalancedChen.P5Z.ActualCompactRankTwo.eventually_compact_rankTwo_smooth_signedPP]
  let accepted : Array Name := #[
    `ImbalancedChen.P3BActualMediumFamily.exists_actual_medium_family_nonmodulus_licences,
    `ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs,
    `ImbalancedChen.Part3.MarkedMediumSquarefreeReturn.eventually_squarefree_sub_medium_log_saving,
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support,
    `ImbalancedChen.P3BActualAttachedCoarseCap.activeModuli_geometry,
    `ImbalancedChen.P3BActualSmoothProjectedBudget.eventually_projectedChart_properPower_logAccuracy_for_moduli,
    `ImbalancedChen.P3BActualSmoothProjectedCharts.eventually_primeProductSignedError_eq_projected_heathBrown_charts_for_moduli,
    `ImbalancedChen.attachedUpperCoefficient,
    `ImbalancedChen.actualExtendedThirdCompactInitialPolicy_first_iff,
    `ImbalancedChen.mem_firstExitRetainedModuli_iff_validSelection,
    `ImbalancedChen.actualSmallRosserPlus_active]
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
  liftIO <| IO.FS.writeFile "f043_actual_compact_rank_two_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_COMPACT_RANK_TWO_GRAPH_WRITTEN nodes={nodes.size}"

