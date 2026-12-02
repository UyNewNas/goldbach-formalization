import ImbalancedChen.Part3PrincipalRealLatticeFourierZeta
import Lean

#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.integerCRow_zero_real
#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeHorizontal_continuous
#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeHorizontal_periodic
#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeTraceCircle_fourierCoeff
#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.positiveRowIntegral_norm_summable
#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.positiveRows_intervalIntegral_tsum
#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeScalarFourier_eq_rows
#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.integerCRow_zero_eq_zeta
#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeScalarFourier_zero
#print axioms ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeScalarFourier_nonzero

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.integerCRow_zero_real,
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeHorizontal_continuous,
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeHorizontal_periodic,
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeTraceCircle_fourierCoeff,
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.positiveRowIntegral_norm_summable,
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.positiveRows_intervalIntegral_tsum,
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeScalarFourier_eq_rows,
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.integerCRow_zero_eq_zeta,
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeScalarFourier_zero,
    `ImbalancedChen.Part3.PrincipalRealLatticeFourier20261202.realLatticeScalarFourier_nonzero]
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
    let typeConstants := ci.type.getUsedConstants
    let proofValueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson proofValueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ proofValueConstants do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_principal_real_lattice_fourier_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_REAL_LATTICE_FOURIER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
