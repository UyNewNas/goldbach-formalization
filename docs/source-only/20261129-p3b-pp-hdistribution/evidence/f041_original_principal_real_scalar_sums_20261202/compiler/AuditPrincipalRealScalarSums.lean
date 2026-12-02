import ImbalancedChen.Part3PrincipalRealScalarSums
import Lean

#print axioms ImbalancedChen.Part3.NormalizedEisensteinPrimeAmplitude20261026b.normalizedDivisorAmplitude
#print axioms ImbalancedChen.Part3.PrincipalRealScalarSums20261202.pnat_rpow_tsum_eq_zeta
#print axioms ImbalancedChen.Part3.PrincipalRealScalarSums20261202.positiveCScalarFourier_tsum_zero
#print axioms ImbalancedChen.Part3.PrincipalRealScalarSums20261202.pnat_signed_divisor_tsum
#print axioms ImbalancedChen.Part3.PrincipalRealScalarSums20261202.fourierBesselTerm_zero_eq_amplitude
#print axioms ImbalancedChen.Part3.PrincipalRealScalarSums20261202.positiveCScalarFourier_tsum_nonzero

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.NormalizedEisensteinPrimeAmplitude20261026b.normalizedDivisorAmplitude,
    `ImbalancedChen.Part3.PrincipalRealScalarSums20261202.pnat_rpow_tsum_eq_zeta,
    `ImbalancedChen.Part3.PrincipalRealScalarSums20261202.positiveCScalarFourier_tsum_zero,
    `ImbalancedChen.Part3.PrincipalRealScalarSums20261202.pnat_signed_divisor_tsum,
    `ImbalancedChen.Part3.PrincipalRealScalarSums20261202.fourierBesselTerm_zero_eq_amplitude,
    `ImbalancedChen.Part3.PrincipalRealScalarSums20261202.positiveCScalarFourier_tsum_nonzero]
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
  liftIO <| IO.FS.writeFile "principal_real_scalar_sums_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"PRINCIPAL_REAL_SCALAR_SUMS_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
