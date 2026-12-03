import ImbalancedChen.P3BActualMarkedBoundaryHarmonic
import Lean

#print axioms ImbalancedChen.P5Z.All16MarkedCommonFineSource.actual_whole_cell_remainder_totient_mesh_bound
#print axioms ImbalancedChen.P5Z.All16MarkedCommonFineSource.eventually_actual_whole_cell_remainder_totient_log_saving
#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_boundary_log_saving

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.actual_whole_cell_remainder_totient_mesh_bound,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.eventually_actual_whole_cell_remainder_totient_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_joint_singleton_boundary_log_saving]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.active_whole_cell_remainder_near_faces,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.sum_reciprocal_totient_le_log,
    `ImbalancedChen.Certificates.PairedV2.FullMask.P1E0E1.pairRegion,
    `ImbalancedChen.Certificates.PairedV2.FullMask.P1E0E1.pairCell,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSingletonSmoothWeight,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSupport,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.nativeMask,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.certifiedWholeKeys,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.rankedWholeModuli]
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
  liftIO <| IO.FS.writeFile "f043_actual_marked_boundary_harmonic_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_MARKED_BOUNDARY_HARMONIC_GRAPH_WRITTEN nodes={nodes.size}"

