import ImbalancedChen.P3BActualCompactPaidModuli
import Lean

#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_compact_short_subset_occupied_retained_modes
#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_compact_short_occupied_retained_modes
#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_compact_short_smooth_signedPP
#print axioms ImbalancedChen.P5Z.ActualCompactRankTwo.compact_unpaid_modulus_factors
#print axioms ImbalancedChen.P5Z.ActualCompactRankTwo.eventually_compact_short_or_rankTwo_occupied_retained_modes

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_compact_short_subset_occupied_retained_modes,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_compact_short_occupied_retained_modes,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_compact_short_smooth_signedPP,
    `ImbalancedChen.P5Z.ActualCompactRankTwo.compact_unpaid_modulus_factors,
    `ImbalancedChen.P5Z.ActualCompactRankTwo.eventually_compact_short_or_rankTwo_occupied_retained_modes]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.ActualCompactRankTwo.eventually_compact_rankTwo_occupied_retained_modes,
    `ImbalancedChen.P5Z.ActualCompactRankTwo.rankTwoModuli_subset,
    `ImbalancedChen.actualSmallRoughRho_ne_zero_factors,
    `ImbalancedChen.fixedRoughSupport_primeFactors_mem,
    `ImbalancedChen.P3BActualAttachedCoarseCap.activeModuli_geometry,
    `ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs,
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support]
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
  liftIO <| IO.FS.writeFile "f043_actual_compact_paid_moduli_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_COMPACT_PAID_MODULI_GRAPH_WRITTEN nodes={nodes.size}"

