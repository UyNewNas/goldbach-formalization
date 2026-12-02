import ImbalancedChen.Part3ActualFourierBesselLogL2
import Lean

#print axioms P3CuspHorizontalDerivativeParsevalSourceOnly.derivative_zero_coefficient
#print axioms P3CuspHorizontalDerivativeParsevalSourceOnly.derivative_fourier_coefficient
#print axioms ImbalancedChen.Part3.ActualMaassFourierODE20261026a.coefficient_eq_fourierCoeffOn
#print axioms ImbalancedChen.Part3.ActualMaassFourierODE20261026a.coefficient_contDiffOn_two
#print axioms ImbalancedChen.Part3.ActualMaassFourierODE20261026a.coefficient_partialX_twice
#print axioms ImbalancedChen.Part3.ActualMaassFourierODE20261026a.actual_coefficient_maass_ode
#print axioms ImbalancedChen.Part3.ActualFourierBesselConjugation20261026a.normalizedHeight_bessel_equation
#print axioms ImbalancedChen.Part3.ActualFourierBesselConjugation20261026a.coefficient_recovery
#print axioms ImbalancedChen.Part3.ActualFourierBesselConjugation20261026a.actual_fourier_bessel_jet
#print axioms ImbalancedChen.Part3.ActualFourierBesselLogL220261026a.logarithmicMode_sq_integrable_iff
#print axioms ImbalancedChen.Part3.ActualFourierBesselLogL220261026a.logarithmicMode_energy_exact
#print axioms ImbalancedChen.Part3.ActualFourierBesselLogL220261026a.coefficient_norm_sq_le_slice
#print axioms ImbalancedChen.Part3.ActualFourierBesselLogL220261026a.actual_fourier_log_bessel_memLp_of_strip

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`P3CuspHorizontalDerivativeParsevalSourceOnly.derivative_zero_coefficient,
    `P3CuspHorizontalDerivativeParsevalSourceOnly.derivative_fourier_coefficient,
    `ImbalancedChen.Part3.ActualMaassFourierODE20261026a.coefficient_eq_fourierCoeffOn,
    `ImbalancedChen.Part3.ActualMaassFourierODE20261026a.coefficient_contDiffOn_two,
    `ImbalancedChen.Part3.ActualMaassFourierODE20261026a.coefficient_partialX_twice,
    `ImbalancedChen.Part3.ActualMaassFourierODE20261026a.actual_coefficient_maass_ode,
    `ImbalancedChen.Part3.ActualFourierBesselConjugation20261026a.normalizedHeight_bessel_equation,
    `ImbalancedChen.Part3.ActualFourierBesselConjugation20261026a.coefficient_recovery,
    `ImbalancedChen.Part3.ActualFourierBesselConjugation20261026a.actual_fourier_bessel_jet,
    `ImbalancedChen.Part3.ActualFourierBesselLogL220261026a.logarithmicMode_sq_integrable_iff,
    `ImbalancedChen.Part3.ActualFourierBesselLogL220261026a.logarithmicMode_energy_exact,
    `ImbalancedChen.Part3.ActualFourierBesselLogL220261026a.coefficient_norm_sq_le_slice,
    `ImbalancedChen.Part3.ActualFourierBesselLogL220261026a.actual_fourier_log_bessel_memLp_of_strip]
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
  liftIO <| IO.FS.writeFile "f041_native_maass_fourier_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_NATIVE_MAASS_FOURIER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
