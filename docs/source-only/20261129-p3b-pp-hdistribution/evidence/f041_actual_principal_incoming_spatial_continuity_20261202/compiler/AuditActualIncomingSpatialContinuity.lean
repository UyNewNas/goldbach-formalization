import ImbalancedChen.Part3ActualIncomingSpatialContinuity
import Lean

#print axioms ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence.principal_nonzero_spatial
#print axioms ImbalancedChen.Part3.CompletedEisensteinCentralHeight.reflectionHeightQuotient_half
#print axioms ImbalancedChen.Part3.CompletedEisensteinCentralHeight.completedConstant_half
#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.completed_principal_spatial
#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.principal_spatial

#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.incoming_spatial

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence.principal_nonzero_spatial,
    `ImbalancedChen.Part3.CompletedEisensteinCentralHeight.reflectionHeightQuotient_half,
    `ImbalancedChen.Part3.CompletedEisensteinCentralHeight.completedConstant_half,
    `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.completed_principal_spatial,
    `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.principal_spatial,
    `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.incoming_spatial]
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
  liftIO <| IO.FS.writeFile "f041_incoming_spatial_continuity_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_INCOMING_SPATIAL_CONTINUITY_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
