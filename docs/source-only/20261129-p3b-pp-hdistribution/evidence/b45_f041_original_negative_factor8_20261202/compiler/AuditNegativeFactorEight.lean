import ImbalancedChen.Part3ActualOppositeContinuousWeight
import Lean

#print axioms ImbalancedChen.Part3.ComplexOrderKPositiveLaplace20261025a.tiltedDensity_integral
#print axioms ImbalancedChen.Part3.ActualKUnequalHyperbolicDistance20261026b.weightedDistanceKernel_integrable
#print axioms ImbalancedChen.Part3.ActualKUnequalHyperbolicDistance20261026b.actual_K_unequal_distance_full_line
#print axioms ImbalancedChen.Part3.ActualOppositeKProduct20261112.opposite_product
#print axioms ImbalancedChen.Part3.ActualOppositeBesselTransform20261112.induced_transform
#print axioms ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112.transformed_probes
#print axioms ImbalancedChen.Part3.ActualOppositeBesselTransform20261112.induced_weight

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ComplexOrderKPositiveLaplace20261025a.tiltedDensity_integral,
    `ImbalancedChen.Part3.ActualKUnequalHyperbolicDistance20261026b.weightedDistanceKernel_integrable,
    `ImbalancedChen.Part3.ActualKUnequalHyperbolicDistance20261026b.actual_K_unequal_distance_full_line,
    `ImbalancedChen.Part3.ActualOppositeKProduct20261112.opposite_product,
    `ImbalancedChen.Part3.ActualOppositeBesselTransform20261112.induced_transform,
    `ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112.transformed_probes,
    `ImbalancedChen.Part3.ActualOppositeBesselTransform20261112.induced_weight]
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
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Project declarations recursively expanded with separate type and proof-value edges; external declarations remain recorded boundary leaves. Kernel replay covers the new modules; imported suppliers retain their prior receipts."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_negative_factor8_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_NEGATIVE_FACTOR8_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
