import ImbalancedChen.Part3PrincipalRealPositiveC
import Lean

#print axioms ImbalancedChen.Part3.PowerSeedPeriodization.powerSeed_translates_locally_summable_norm
#print axioms ImbalancedChen.Part3.PowerSeedPeriodization.periodizedPowerSeed_fourier_unfold
#print axioms ImbalancedChen.Part3.PrincipalRealPositiveC20261202.signed_real_lattice_tsum
#print axioms ImbalancedChen.Part3.PrincipalRealPositiveC20261202.positiveCRow_periodized
#print axioms ImbalancedChen.Part3.PrincipalRealPositiveC20261202.signed_real_lattice_periodized
#print axioms ImbalancedChen.Part3.PrincipalRealPositiveC20261202.all_residues_shift_phase
#print axioms ImbalancedChen.Part3.PrincipalRealPositiveC20261202.positiveCScalarFourier_eq
#print axioms ImbalancedChen.Part3.PrincipalRealPositiveC20261202.positiveCScalarFourier_zero
#print axioms ImbalancedChen.Part3.PrincipalRealPositiveC20261202.positiveCScalarFourier_nonzero

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.PowerSeedPeriodization.powerSeed_translates_locally_summable_norm,
    `ImbalancedChen.Part3.PowerSeedPeriodization.periodizedPowerSeed_fourier_unfold,
    `ImbalancedChen.Part3.PrincipalRealPositiveC20261202.signed_real_lattice_tsum,
    `ImbalancedChen.Part3.PrincipalRealPositiveC20261202.positiveCRow_periodized,
    `ImbalancedChen.Part3.PrincipalRealPositiveC20261202.signed_real_lattice_periodized,
    `ImbalancedChen.Part3.PrincipalRealPositiveC20261202.all_residues_shift_phase,
    `ImbalancedChen.Part3.PrincipalRealPositiveC20261202.positiveCScalarFourier_eq,
    `ImbalancedChen.Part3.PrincipalRealPositiveC20261202.positiveCScalarFourier_zero,
    `ImbalancedChen.Part3.PrincipalRealPositiveC20261202.positiveCScalarFourier_nonzero]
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
  liftIO <| IO.FS.writeFile "f041_principal_real_positive_c_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_REAL_POSITIVE_C_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
