import ImbalancedChen.Part3Gamma0ActualParabolicUnfolding
import Lean

#print axioms ImbalancedChen.Part3.Gamma0EffectiveFiniteUnfolding20261025a.finite_poincare_unfolding
#print axioms ImbalancedChen.Part3.Gamma0NonnegativePoincareUnfolding20261025a.lintegral_fullSeedTrace
#print axioms ImbalancedChen.Part3.Gamma0ComplexL1PoincareUnfolding20261025a.complex_carrier_unfolding
#print axioms ImbalancedChen.Part3.Gamma0ComplexL1PoincareUnfolding20261025a.complex_poincare_unfolding
#print axioms ImbalancedChen.Part3.GammaInfinityTranslationStrip20261025a.translate_measurePreserving
#print axioms ImbalancedChen.Part3.GammaInfinityTranslationStrip20261025a.infinityProjection_injOn_strip
#print axioms ImbalancedChen.Part3.Gamma0ParabolicEffectiveDecomposition20261025a.parabolicEffectiveEquiv
#print axioms ImbalancedChen.Part3.Gamma0ParabolicEffectiveDecomposition20261025a.nonnegative_effective_trace_eq_parabolic
#print axioms ImbalancedChen.Part3.Gamma0ActualParabolicUnfolding20261025a.parabolic_absolute_convergence_carrier
#print axioms ImbalancedChen.Part3.Gamma0ActualParabolicUnfolding20261025a.complex_parabolic_carrier_unfolding
#print axioms ImbalancedChen.Part3.Gamma0ActualParabolicUnfolding20261025a.complex_parabolic_quotient_unfolding

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.Gamma0EffectiveFiniteUnfolding20261025a.finite_poincare_unfolding,
    `ImbalancedChen.Part3.Gamma0NonnegativePoincareUnfolding20261025a.lintegral_fullSeedTrace,
    `ImbalancedChen.Part3.Gamma0ComplexL1PoincareUnfolding20261025a.complex_carrier_unfolding,
    `ImbalancedChen.Part3.Gamma0ComplexL1PoincareUnfolding20261025a.complex_poincare_unfolding,
    `ImbalancedChen.Part3.GammaInfinityTranslationStrip20261025a.translate_measurePreserving,
    `ImbalancedChen.Part3.GammaInfinityTranslationStrip20261025a.infinityProjection_injOn_strip,
    `ImbalancedChen.Part3.Gamma0ParabolicEffectiveDecomposition20261025a.parabolicEffectiveEquiv,
    `ImbalancedChen.Part3.Gamma0ParabolicEffectiveDecomposition20261025a.nonnegative_effective_trace_eq_parabolic,
    `ImbalancedChen.Part3.Gamma0ActualParabolicUnfolding20261025a.parabolic_absolute_convergence_carrier,
    `ImbalancedChen.Part3.Gamma0ActualParabolicUnfolding20261025a.complex_parabolic_carrier_unfolding,
    `ImbalancedChen.Part3.Gamma0ActualParabolicUnfolding20261025a.complex_parabolic_quotient_unfolding]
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
  liftIO <| IO.FS.writeFile "actual_parabolic_unfolding_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"PARABOLIC_UNFOLDING_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
