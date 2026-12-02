import ImbalancedChen.Part3ActualPrincipalCriticalIdentity
import Lean

#print axioms ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a.PrincipalInitialRealRay
#print axioms ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a.completedActualEisenstein_SL2_invariant_of_initial_real
#print axioms ImbalancedChen.Part3.ActualPrincipalOldformRemoval20261102r.pnatDilate_eq_degeneracy
#print axioms ImbalancedChen.Part3.ActualPrincipalOldformRemoval20261102r.principal_dilation_Gamma0_invariant_of_initial_real
#print axioms ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.principalIncoming_Gamma0_invariant_of_initial_real

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a.PrincipalInitialRealRay,
    `ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a.completedActualEisenstein_SL2_invariant_of_initial_real,
    `ImbalancedChen.Part3.ActualPrincipalOldformRemoval20261102r.pnatDilate_eq_degeneracy,
    `ImbalancedChen.Part3.ActualPrincipalOldformRemoval20261102r.principal_dilation_Gamma0_invariant_of_initial_real,
    `ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110.principalIncoming_Gamma0_invariant_of_initial_real]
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
  liftIO <| IO.FS.writeFile "principal_critical_identity_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"PRINCIPAL_CRITICAL_IDENTITY_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
