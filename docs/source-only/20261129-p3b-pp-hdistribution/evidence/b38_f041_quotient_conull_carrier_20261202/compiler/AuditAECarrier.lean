import ImbalancedChen.Part3Gamma0QuotientConullTransport
import Lean

#print axioms ImbalancedChen.Part3.Gamma0EffectiveActionKernel20261024z.gamma0_actionKernel_iff
#print axioms ImbalancedChen.Part3.Gamma0EffectiveActionKernel20261024z.effective_measure_smul
#print axioms ImbalancedChen.Part3.Gamma0FiniteCarrierExactMeasure20261024zz.modularFDBoundary_null
#print axioms ImbalancedChen.Part3.Gamma0FiniteCarrierExactMeasure20261024zz.gamma0Carrier_measure_eq_index
#print axioms ImbalancedChen.Part3.Gamma0CarrierInteriorUniqueness20261025a.gamma0_open_to_closed_center
#print axioms ImbalancedChen.Part3.Gamma0CarrierInteriorUniqueness20261025a.gamma0BoundaryCarrier_null
#print axioms ImbalancedChen.Part3.Gamma0CarrierAESection20261025a.orbitProjection_carrier_ae_injective
#print axioms ImbalancedChen.Part3.Gamma0CarrierAESection20261025a.reducedCarrier_pushforward_eq
#print axioms ImbalancedChen.Part3.Gamma0CarrierMeasurableInverse20261025a.reducedProjection_measurableEmbedding
#print axioms ImbalancedChen.Part3.Gamma0QuotientConullTransport20261025a.reducedProjection_map_measure
#print axioms ImbalancedChen.Part3.Gamma0QuotientConullTransport20261025a.reducedProjection_range_ae

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.Gamma0EffectiveActionKernel20261024z.gamma0_actionKernel_iff,
    `ImbalancedChen.Part3.Gamma0EffectiveActionKernel20261024z.effective_measure_smul,
    `ImbalancedChen.Part3.Gamma0FiniteCarrierExactMeasure20261024zz.modularFDBoundary_null,
    `ImbalancedChen.Part3.Gamma0FiniteCarrierExactMeasure20261024zz.gamma0Carrier_measure_eq_index,
    `ImbalancedChen.Part3.Gamma0CarrierInteriorUniqueness20261025a.gamma0_open_to_closed_center,
    `ImbalancedChen.Part3.Gamma0CarrierInteriorUniqueness20261025a.gamma0BoundaryCarrier_null,
    `ImbalancedChen.Part3.Gamma0CarrierAESection20261025a.orbitProjection_carrier_ae_injective,
    `ImbalancedChen.Part3.Gamma0CarrierAESection20261025a.reducedCarrier_pushforward_eq,
    `ImbalancedChen.Part3.Gamma0CarrierMeasurableInverse20261025a.reducedProjection_measurableEmbedding,
    `ImbalancedChen.Part3.Gamma0QuotientConullTransport20261025a.reducedProjection_map_measure,
    `ImbalancedChen.Part3.Gamma0QuotientConullTransport20261025a.reducedProjection_range_ae]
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
  liftIO <| IO.FS.writeFile "ae_carrier_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"AE_CARRIER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
