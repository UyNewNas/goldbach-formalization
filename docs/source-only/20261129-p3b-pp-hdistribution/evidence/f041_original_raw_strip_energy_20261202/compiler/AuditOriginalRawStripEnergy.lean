import ImbalancedChen.Part3CanonicalHighStripRawEnergy
import Lean

#print axioms ImbalancedChen.Part3.ActualQuotientHighStripL220261026a.actualHighStrip_measurable
#print axioms ImbalancedChen.Part3.MaassWeightedCoordinateL220261024zz.chartPullback_at_upper
#print axioms ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.canonical_real_integrable_iff_chart
#print axioms ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.rawRectangle_measurable
#print axioms ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.rawRectangle_subset_upper
#print axioms ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.rawRectangle_chart_preimage
#print axioms ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.high_strip_integrable_iff_raw
#print axioms ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.cellInclusion_measurableEmbedding
#print axioms ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.cellInclusion_map
#print axioms ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.canonical_high_strip_raw_energy

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualQuotientHighStripL220261026a.actualHighStrip_measurable,
    `ImbalancedChen.Part3.MaassWeightedCoordinateL220261024zz.chartPullback_at_upper,
    `ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.canonical_real_integrable_iff_chart,
    `ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.rawRectangle_measurable,
    `ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.rawRectangle_subset_upper,
    `ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.rawRectangle_chart_preimage,
    `ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.high_strip_integrable_iff_raw,
    `ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.cellInclusion_measurableEmbedding,
    `ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.cellInclusion_map,
    `ImbalancedChen.Part3.CanonicalHighStripRawEnergy20261026b.canonical_high_strip_raw_energy]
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
  liftIO <| IO.FS.writeFile "f041_original_raw_strip_energy_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ORIGINAL_RAW_STRIP_ENERGY_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
