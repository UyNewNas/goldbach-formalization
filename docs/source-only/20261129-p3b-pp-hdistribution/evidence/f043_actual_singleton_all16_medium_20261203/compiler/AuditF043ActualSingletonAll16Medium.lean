import ImbalancedChen.P3BActualSingletonAll16Medium
import Lean

#print axioms ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.actual_computed_selected_beta_monomials
#print axioms ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.all16_cell_cutoff_of_budget
#print axioms ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.exists_computed_all16_medium_numeric_threshold
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_all16_medium_log_saving

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.actual_computed_selected_beta_monomials,
    `ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.all16_cell_cutoff_of_budget,
    `ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.exists_computed_all16_medium_numeric_threshold,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_all16_medium_log_saving]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_medium_eq_atom_sum,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_medium_nonmodulus_licences,
    `ImbalancedChen.P5Z.OriginalNearCapRealEndpointGeometry.actual_padded_endpoint_reserves,
    `ImbalancedChen.P5Z.OriginalNearCapRealEndpointGeometry.endpointPadding_positive,
    `ImbalancedChen.P5Z.SelectedRealEndpointSupport.original_full_endpoint_append_support,
    `ImbalancedChen.P5Z.SelectedRealEndpointSupport.log_squares_support,
    `ImbalancedChen.P5Z.SelectedRealEndpointSupport.endpoint_list_product,
    `ImbalancedChen.P5Z.PresievedRoughEndpointAllocation.endpoints_original_dwell,
    `ImbalancedChen.P5Z.ActualInnerWholeEndpointCapacity.actual_inner_endpoint_inputs,
    `ImbalancedChen.actualTwoCapacityGreedy_correct,
    `ImbalancedChen.selectedPair_monomials,
    `ImbalancedChen.P5Z.ActualSmallBetaMonomialCost.third_factor_beta_cost,
    `ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.actual_computed_W_beta_monomials,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.whole_cell_owner_discrepancy_eq_dyadic,
    `ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.numeric_downward,
    `ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs,
    `ImbalancedChen.P5Z.OriginalCommonBetaActualParameters.cutoffMin_le_cell,
    `ImbalancedChen.P5Z.U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_cell,
    `ImbalancedChen.P5Z.U1011OriginalSixteenNearCapCommonSmallParameters.ellMax_le_cell]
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
  liftIO <| IO.FS.writeFile "f043_actual_singleton_all16_medium_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_SINGLETON_ALL16_MEDIUM_GRAPH_WRITTEN nodes={nodes.size}"

