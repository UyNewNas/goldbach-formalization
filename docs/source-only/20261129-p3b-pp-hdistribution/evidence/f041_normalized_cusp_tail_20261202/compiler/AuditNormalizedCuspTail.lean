import ImbalancedChen.Part3NormalizedCuspRawStripEnergy
import Lean

#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.effective_action_at_reduced_injective
#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injective_region_trace_zero_or_one
#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injectiveRegionIndicator_measurable
#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.quotientInjectiveRegion_measurable
#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injectiveRegionIndicator_zero_or_one
#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injectiveRegionIndicator_eq_indicator
#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.fullSeedTrace_quotient_weight
#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injectiveRegion_quotient_weight_ae
#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.quotient_injective_region_lintegral
#print axioms ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.quotient_injective_region_map_measure
#print axioms ImbalancedChen.Part3.NormalizedCuspCompactQuotientLp20261026b.frameAction_measurableEmbedding
#print axioms ImbalancedChen.Part3.NormalizedCuspCompactQuotientLp20261026b.frameAction_restrict_measurePreserving
#print axioms ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedPhysicalHighStrip_measurable
#print axioms ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedPhysicalHighStrip_orbit_injective
#print axioms ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedQuotientHighTail_measurable
#print axioms ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedCuspQuotientMap_measurable
#print axioms ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalized_high_cusp_map_measure
#print axioms ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedHighCusp_measurePreserving
#print axioms ImbalancedChen.Part3.UpperRectangleMollifierGeometry20261026b.upperRectangle_isCompact
#print axioms ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalized_cusp_quotient_raw_strip_energy

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.effective_action_at_reduced_injective,
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injective_region_trace_zero_or_one,
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injectiveRegionIndicator_measurable,
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.quotientInjectiveRegion_measurable,
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injectiveRegionIndicator_zero_or_one,
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injectiveRegionIndicator_eq_indicator,
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.fullSeedTrace_quotient_weight,
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.injectiveRegion_quotient_weight_ae,
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.quotient_injective_region_lintegral,
    `ImbalancedChen.Part3.GammaInjectiveRegionMeasure20261026b.quotient_injective_region_map_measure,
    `ImbalancedChen.Part3.NormalizedCuspCompactQuotientLp20261026b.frameAction_measurableEmbedding,
    `ImbalancedChen.Part3.NormalizedCuspCompactQuotientLp20261026b.frameAction_restrict_measurePreserving,
    `ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedPhysicalHighStrip_measurable,
    `ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedPhysicalHighStrip_orbit_injective,
    `ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedQuotientHighTail_measurable,
    `ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedCuspQuotientMap_measurable,
    `ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalized_high_cusp_map_measure,
    `ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalizedHighCusp_measurePreserving,
    `ImbalancedChen.Part3.UpperRectangleMollifierGeometry20261026b.upperRectangle_isCompact,
    `ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b.normalized_cusp_quotient_raw_strip_energy]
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
  liftIO <| IO.FS.writeFile "f041_normalized_cusp_tail_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_NORMALIZED_CUSP_TAIL_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
