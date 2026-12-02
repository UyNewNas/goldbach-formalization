import ImbalancedChen.Part3ActualNativeSpatialContinuity
import ImbalancedChen.Part3ActualCompletedPrincipalInitialHalfPlane
import Lean

#print axioms ImbalancedChen.Part3.ActualYoungCriticalD20261110.criticalD_spatial
#print axioms ImbalancedChen.Part3.ActualYoungCriticalCusps20261110.continuedDAt_spatial
#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.channel_spatial
#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.native_spatial

#print axioms ImbalancedChen.Part3.ActualYoungCriticalD20261110.ordinary_initial_conductor_one
#print axioms ImbalancedChen.Part3.ActualYoungCriticalD20261110.criticalD_initial_conductor_one
#print axioms ImbalancedChen.Part3.ActualYoungCriticalCusps20261110.continuedDAt_initial_conductor_one

#check ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a.completedActualEisenstein_eq_initial
#check ImbalancedChen.Part3.ActualYoungCriticalD20261110.original_D_eq_oldform_cramer

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ActualYoungCriticalD20261110.criticalD_spatial, `ImbalancedChen.Part3.ActualYoungCriticalCusps20261110.continuedDAt_spatial, `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.channel_spatial, `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.native_spatial, `ImbalancedChen.Part3.ActualYoungCriticalD20261110.ordinary_initial_conductor_one, `ImbalancedChen.Part3.ActualYoungCriticalD20261110.criticalD_initial_conductor_one, `ImbalancedChen.Part3.ActualYoungCriticalCusps20261110.continuedDAt_initial_conductor_one]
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
  liftIO <| IO.FS.writeFile "f041_native_young_canonical_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_NATIVE_YOUNG_CANONICAL_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
