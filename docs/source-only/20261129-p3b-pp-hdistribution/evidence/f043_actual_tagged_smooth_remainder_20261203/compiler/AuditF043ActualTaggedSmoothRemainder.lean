import ImbalancedChen.P3BActualTaggedSmoothRemainder
import Lean

example (P : ℕ) (N C M V : ℝ) (hV : 0 < V) :
    C * V^14 * (M*N/V^(P+14)) = C*M*N/V^P := by
  rw [pow_add]
  field_simp [hV.ne']

#print axioms ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_remainder

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_remainder]
  let accepted : Array Name := #[
    `ImbalancedChen.P3BActualTaggedRankTwo.eventually_tagged_paid_occupied_medium_modes,
    `ImbalancedChen.P3BActualTaggedUnitSlots.eventually_tagged_unitSlot_occupied_medium_modes,
    `ImbalancedChen.P3BActualTaggedRegularSum.eventually_physical_eligible_cells_occupied_medium_modes,
    `ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support,
    `ImbalancedChen.P3BActualSmoothFourierInsertion.exists_signedBlock_fourier_truncation_bound,
    `ImbalancedChen.P3BActualSmoothProjectedBudget.eventually_projectedChart_properPower_logAccuracy_for_moduli,
    `ImbalancedChen.P3BActualSmoothProjectedCharts.eventually_primeProductSignedError_eq_projected_heathBrown_charts_for_moduli]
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
  liftIO <| IO.FS.writeFile "f043_tagged_smooth_remainder_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_TAGGED_SMOOTH_REMAINDER_GRAPH_WRITTEN nodes={nodes.size}"

