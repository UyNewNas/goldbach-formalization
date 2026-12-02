import ImbalancedChen.Part3ActualCharacterAutomorphicContinuation
import ImbalancedChen.Part3ActualContinuousNativeQuotient
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110.completed_oldform_invariant
#print axioms ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.incoming_invariant
#print axioms ImbalancedChen.Part3.ActualYoungCriticalD20261110.criticalD_invariant
#print axioms ImbalancedChen.Part3.ActualYoungCriticalCusps20261110.continuedDAt_invariant
#print axioms ImbalancedChen.Part3.ActualContinuousClassFourier20261110.channel_invariant
#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.native_invariant
#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.quotientProfile
#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.quotientProfile_projection
#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.quotientProfile_continuous
#print axioms ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.quotientProfile_measurable

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110.completed_oldform_invariant,
    `ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.incoming_invariant,
    `ImbalancedChen.Part3.ActualYoungCriticalD20261110.criticalD_invariant,
    `ImbalancedChen.Part3.ActualYoungCriticalCusps20261110.continuedDAt_invariant,
    `ImbalancedChen.Part3.ActualContinuousClassFourier20261110.channel_invariant,
    `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.native_invariant,
    `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.quotientProfile,
    `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.quotientProfile_projection,
    `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.quotientProfile_continuous,
    `ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110.quotientProfile_measurable
  ]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      ((`ImbalancedChen).isPrefixOf env.header.moduleNames[i]! ||
       (`MathlibNt).isPrefixOf env.header.moduleNames[i]!)
  let nameList := fun (ns : Array Name) => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let owner := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!) |>.getD env.header.mainModule
    nodes := nodes.push (Json.mkObj [("name", Json.str n.toString),
      ("module", Json.str owner.toString), ("type_constants", nameList ts),
      ("proof_value_constants", nameList vs)])
    for dep in ts ++ vs do
      if tracked dep && !seen.contains dep then pending := pending.push dep
  liftIO <| IO.FS.writeFile "NativeCharacterQuotient_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"NativeCharacterQuotient_GRAPH_WRITTEN nodes={nodes.size}"
