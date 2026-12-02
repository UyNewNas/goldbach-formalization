import ImbalancedChen.Part3Gamma0QuotientCellPushforward
import ImbalancedChen.Part3CanonicalHyperbolicChartMeasure
import Lean

#print axioms ImbalancedChen.Part3.UpperHalfPlaneHyperbolicMeasure20261024z.hyperbolicMeasure_eq_withDensity
#print axioms ImbalancedChen.Part3.ModularFundamentalFiniteMeasure20261024z.modularFD_finite
#print axioms ImbalancedChen.Part3.ModularFundamentalFiniteMeasure20261024z.modularFD_pos
#print axioms ImbalancedChen.Part3.Gamma0FiniteMeasureCarrier20261024z.gamma0Carrier_finite
#print axioms ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a.carrierPushforward_finite
#print axioms ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a.cellPushforward_gamma0_translate
#print axioms ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.canonical_chart_map_measure
#print axioms ImbalancedChen.Part3.MaassWeakOperatorCore20261024zz.canonical_integral_eq_chart_integral
#print axioms ImbalancedChen.Part3.CompactCuspQuotientGeometricPairing20261025a.chart_integrable_of_canonical_integrable

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.UpperHalfPlaneHyperbolicMeasure20261024z.hyperbolicMeasure_eq_withDensity,
    `ImbalancedChen.Part3.ModularFundamentalFiniteMeasure20261024z.modularFD_finite,
    `ImbalancedChen.Part3.ModularFundamentalFiniteMeasure20261024z.modularFD_pos,
    `ImbalancedChen.Part3.Gamma0FiniteMeasureCarrier20261024z.gamma0Carrier_finite,
    `ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a.carrierPushforward_finite,
    `ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a.cellPushforward_gamma0_translate,
    `ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.canonical_chart_map_measure,
    `ImbalancedChen.Part3.MaassWeakOperatorCore20261024zz.canonical_integral_eq_chart_integral,
    `ImbalancedChen.Part3.CompactCuspQuotientGeometricPairing20261025a.chart_integrable_of_canonical_integrable]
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
    let valueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson valueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ valueConstants do
      let supplierModule := (env.getModuleIdxFor? d).map (fun idx => env.header.moduleNames[idx]!)
      if supplierModule.any (fun m => (`ImbalancedChen).isPrefixOf m) && !seen.contains d then
        pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "canonical_quotient_measure_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"CANONICAL_QUOTIENT_MEASURE_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
