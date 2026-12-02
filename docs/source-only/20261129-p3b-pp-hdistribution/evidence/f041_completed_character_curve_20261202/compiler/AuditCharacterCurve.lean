import ImbalancedChen.Part3ActualCompletedCharacterCurveMeans
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms ImbalancedChen.Part3.FiniteMeasureCauchyParameterIntegral20261026b.disk_derivative_bound
#print axioms ImbalancedChen.Part3.FiniteMeasureCauchyParameterIntegral20261026b.actual_parameter_derivative_aestronglyMeasurable
#print axioms ImbalancedChen.Part3.FiniteMeasureCauchyParameterIntegral20261026b.hasDerivAt_original_integral_of_disk_bound
#print axioms ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.curveMean
#print axioms ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.curve_height
#print axioms ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.completed_character_spatial_all
#print axioms ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.character_curve_entire

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.FiniteMeasureCauchyParameterIntegral20261026b.disk_derivative_bound,
    `ImbalancedChen.Part3.FiniteMeasureCauchyParameterIntegral20261026b.actual_parameter_derivative_aestronglyMeasurable,
    `ImbalancedChen.Part3.FiniteMeasureCauchyParameterIntegral20261026b.hasDerivAt_original_integral_of_disk_bound,
    `ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.curveMean,
    `ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.curve_height,
    `ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.completed_character_spatial_all,
    `ImbalancedChen.Part3.ActualCompletedCurveMeans20261110.character_curve_entire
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
  liftIO <| IO.FS.writeFile "character_curve_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"CHARACTER_CURVE_GRAPH_WRITTEN nodes={nodes.size}"
