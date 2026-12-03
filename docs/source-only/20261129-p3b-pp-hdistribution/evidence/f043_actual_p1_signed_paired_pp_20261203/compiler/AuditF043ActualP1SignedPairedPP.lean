import ImbalancedChen.P3BActualP1SignedPairedPP
import Lean

#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_actual_p1_signed_smooth_paired_PP

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_actual_p1_signed_smooth_paired_PP]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.eventually_whole_cell_paired_smooth_signedPP,
    `ImbalancedChen.p5z_markedProductWeight_le,
    `ImbalancedChen.p5z_markedProductWeight_nonneg,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.certified_wholeCells_partition_signed_error,
    `ImbalancedChen.P5Z.All16MarkedCommonFineSource.eventually_actual_whole_cell_remainder_totient_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedArithmeticSupport.actual_joint_arithmetic_support,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSupport,
    `ImbalancedChen.Certificates.PairedV2.FullMask.P1E0E1.pairRegion]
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
  liftIO <| IO.FS.writeFile "f043_actual_p1_signed_paired_pp_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_P1_SIGNED_PAIRED_PP_GRAPH_WRITTEN nodes={nodes.size}"

