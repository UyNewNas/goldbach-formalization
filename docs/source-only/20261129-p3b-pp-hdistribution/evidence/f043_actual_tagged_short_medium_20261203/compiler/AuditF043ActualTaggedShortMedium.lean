import ImbalancedChen.P3BActualTaggedShortMedium
import Lean

#print axioms ImbalancedChen.P3BActualTaggedShortMedium.eventually_tagged_short_occupied_retained_modes
#print axioms ImbalancedChen.P3BActualTaggedShortMedium.nonshort_active_factors

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.P3BActualTaggedShortMedium.eventually_tagged_short_occupied_retained_modes, `ImbalancedChen.P3BActualTaggedShortMedium.nonshort_active_factors]
  let accepted : Array Name := #[
    `ImbalancedChen.P3BActualMediumFamily.exists_actual_medium_family_nonmodulus_licences,
    `ImbalancedChen.P3BActualMediumFamily.eventually_occupied_medium_mode_error_eq_atom_sum,
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support,
    `ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.support_coprime_target,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.rho_abs_le_one,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.rho_at_product]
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
  liftIO <| IO.FS.writeFile "f043_tagged_short_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_TAGGED_SHORT_GRAPH_WRITTEN nodes={nodes.size}"

