import ImbalancedChen.P3BActualSingletonMediumMeshSum
import Lean

#print axioms ImbalancedChen.P5Z.All16MarkedCommonFineSource.certified_wholeCells_partition_signed_error
#print axioms ImbalancedChen.P5Z.All16MarkedCommonFineSource.active_whole_cell_remainder_near_faces
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_medium_whole_mesh_log_saving

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.certified_wholeCells_partition_signed_error,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.active_whole_cell_remainder_near_faces,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_medium_whole_mesh_log_saving]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.exists_actual_joint_singleton_all16_medium_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.joint_modulus_injective,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSupport,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.P5Z.OriginalJointCommonBetaModel.parameters_on_joint_row,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.whole_prefix_owner,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.wholeCellModuli,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.vectors_log_cell,
    `ImbalancedChen.P5Z.PresievedRoughSlotAffineGates.original_upper_prefix_iff_log,
    `ImbalancedChen.P5Z.OriginalOrdinaryCommonBetaModel.ordinary_rough_coefficient,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.nativeMask]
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
  liftIO <| IO.FS.writeFile "f043_actual_singleton_medium_mesh_sum_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_SINGLETON_MEDIUM_MESH_SUM_GRAPH_WRITTEN nodes={nodes.size}"

