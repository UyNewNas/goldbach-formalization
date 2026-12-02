import ImbalancedChen.Part3ActualContinuousResolution
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms ImbalancedChen.Part3.ActualMarkedContinuousCoordinates20261112.nativeSynthesis
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.synthesis_mem
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.nativeSynthesis_mem
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution_apply
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution_inner
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.fix_centered
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.adjoint_vanishes
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution_perp
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution_eq_projection
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.nativeSynthesis_analysis_eq_projection
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.range_nativeSynthesis
#print axioms ImbalancedChen.Part3.ActualContinuousResolution20261112.continuous_projection_gram

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualMarkedContinuousCoordinates20261112.nativeSynthesis,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.synthesis_mem,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.nativeSynthesis_mem,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution_apply,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution_inner,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.fix_centered,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.adjoint_vanishes,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution_perp,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.resolution_eq_projection,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.nativeSynthesis_analysis_eq_projection,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.range_nativeSynthesis,
    `ImbalancedChen.Part3.ActualContinuousResolution20261112.continuous_projection_gram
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
  liftIO <| IO.FS.writeFile "continuous_resolution_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"CONTINUOUS_RESOLUTION_GRAPH_WRITTEN nodes={nodes.size}"
