import ImbalancedChen.P3BActualSingletonChartSum
import Lean

#print axioms ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_marked_chart_bank_log_saving

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_marked_chart_bank_log_saving]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.eventually_actual_singleton_marked_whole_mesh_fourier_log_saving,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierBlockMass_zero_above,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierBlockMass_at_tuple,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.singletonFourierProfile,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSingletonChartWeight,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointPresievedSigma,
    `ImbalancedChen.P5Z.OriginalJointPresievedCompiler.jointSupport]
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
  liftIO <| IO.FS.writeFile "f043_actual_singleton_chart_sum_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ACTUAL_SINGLETON_CHART_SUM_GRAPH_WRITTEN nodes={nodes.size}"

