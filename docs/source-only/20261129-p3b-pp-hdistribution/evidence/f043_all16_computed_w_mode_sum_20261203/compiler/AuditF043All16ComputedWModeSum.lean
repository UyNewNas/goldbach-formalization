import ImbalancedChen.P3BAll16ComputedWModeSum
import Lean

#print axioms ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_modulus_tensor
#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.whole_cell_medium_mode_eq_dyadic
#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_whole_cell_medium_mode_log_saving

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_cell_signed_modulus_tensor,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.whole_cell_medium_mode_eq_dyadic,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_whole_cell_medium_mode_log_saving]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.whole_cell_computed_dyadic_factors,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_actual_computed_W_medium_signed_saving,
    `ImbalancedChen.P3BActualMediumFamily.Row.mode_error_eq_sum_medium_discrepancies,
    `ImbalancedChen.P3BActualMediumFamily.Row.ownerAtom_in_family]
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
  liftIO <| IO.FS.writeFile "f043_all16_computed_w_mode_sum_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ALL16_COMPUTED_W_MODE_SUM_GRAPH_WRITTEN nodes={nodes.size}"

