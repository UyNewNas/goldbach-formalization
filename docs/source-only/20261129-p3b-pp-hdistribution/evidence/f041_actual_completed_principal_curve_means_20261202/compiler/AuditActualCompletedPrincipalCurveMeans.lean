import ImbalancedChen.Part3ActualCompletedPrincipalCurveMeans
import Lean

#print axioms ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence.nonzeroFrequencyPair_norm_bound
#print axioms ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.completed_principal_spatial
#print axioms ImbalancedChen.Part3.CompletedCompactParameterHeightValues20261026b.rawConstant_continuousOn
#print axioms ImbalancedChen.Part3.CompletedCompactParameterHeightValues20261026b.exists_completedFourier_compact_height_bound
#print axioms ImbalancedChen.Part3.CompletedParameterDiskHeightValues20261026b.exists_completedFourier_disk_height_bound
#print axioms ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.principal_curve_analytic

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence.nonzeroFrequencyPair_norm_bound,
    `ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.completed_principal_spatial,
    `ImbalancedChen.Part3.CompletedCompactParameterHeightValues20261026b.rawConstant_continuousOn,
    `ImbalancedChen.Part3.CompletedCompactParameterHeightValues20261026b.exists_completedFourier_compact_height_bound,
    `ImbalancedChen.Part3.CompletedParameterDiskHeightValues20261026b.exists_completedFourier_disk_height_bound,
    `ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.principal_curve_analytic]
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
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_actual_completed_principal_curve_means_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ACTUAL_COMPLETED_PRINCIPAL_CURVE_MEANS_GRAPH_WRITTEN nodes={nodes.size}"
