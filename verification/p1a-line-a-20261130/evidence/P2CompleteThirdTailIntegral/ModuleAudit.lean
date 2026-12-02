import ImbalancedChen.P2CompleteThirdTailIntegral
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the exact complete F033 tail and its necessary suppliers, including private and generated declarations.
The declaration walk follows their actual transitive project suppliers.
This is a local arithmetic-source closure, not hUpper or the main theorem. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let modules := #[
    `ImbalancedChen.ActualSieveGapTailDecay,
    `ImbalancedChen.ActualSieveGapTailBounds,
    `ImbalancedChen.ActualThirdPrefixTailIntegralCore,
    `ImbalancedChen.ActualExtendedThirdIdealCap,
    `ImbalancedChen.SymmetricTriangleIntegral,
    `ImbalancedChen.ActualExtendedThirdClosedIntegral,
    `ImbalancedChen.ActualExtendedThirdCompactKernelApproximation,
    `ImbalancedChen.Part4ActualThirdTailBound,
    `ImbalancedChen.P2CompleteThirdTailIntegral]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some idx => if modules.contains moduleNames[idx]! then names.push name else names
    | none => names
  let mut counts : Array (Name × Nat) := modules.map (·, 0)
  for name in names.qsort Name.lt do
    let some info := env.find? name | throwError "Missing inventoried declaration {name}"
    if info.isUnsafe then throwError "Unsafe declaration in audited modules: {name}"
    if info.isAxiom then throwError "Unproved axiom in audited modules: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do throwError "Forbidden transitive axiom {ax} in {name}"
    let idx := (env.getModuleIdxFor? name).get!
    let moduleName := moduleNames[idx]!
    counts := counts.map fun (m, n) => (m, if m == moduleName then n + 1 else n)
    let type ← liftTermElabM do return (← Meta.ppExpr info.type).pretty
    let mut deps : Array String := #[]
    for used in info.getUsedConstantsAsSet do deps := deps.push used.toString
    let isTheorem := match info with
      | .thmInfo _ => true
      | _ => false
    let record := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson moduleName.toString),
      ("is_theorem", toJson isTheorem),
      ("type", toJson type),
      ("direct_dependencies", toJson deps),
      ("axioms", toJson (axioms.map Name.toString))]
    liftIO <| IO.println s!"F033_DECL {record.compress}"
  for (m, count) in counts do
    unless count > 0 do throwError "Audited module has no declarations: {m}"
    liftIO <| IO.println s!"F033_MODULE {m} {count}"
  let roots := #[
    `ImbalancedChen.P2CompleteThirdTailIntegral.normalized_gap_hasDerivAt_F033,
    `ImbalancedChen.P2CompleteThirdTailIntegral.normalized_gap_deriv_le_F033,
    `ImbalancedChen.P2CompleteThirdTailIntegral.normalized_gap_decay_F033,
    `ImbalancedChen.P2CompleteThirdTailIntegral.original_manuscript_tail_integral_le_exact_D10,
    `ImbalancedChen.P2CompleteThirdTailIntegral.original_manuscript_tail_integral_le_readable_cost,
    `ImbalancedChen.P2CompleteThirdTailIntegral.strictTailMass_tendsto_zero]
  for root in roots do
    let mut pending := #[root]
    let mut seen : NameSet := {}
    let mut reached : Array Name := #[]
    let mut boundary : Array Name := #[]
    let mut steps := 0
    while !pending.isEmpty do
      steps := steps + 1
      if steps > 500000 then throwError "Bounded declaration closure did not finish"
      let name := pending.back!
      pending := pending.pop
      unless seen.contains name do
        seen := seen.insert name
        let isProject := match env.getModuleIdxFor? name with
          | some idx => "ImbalancedChen.".isPrefixOf moduleNames[idx]!.toString
          | none => false
        if isProject then
          reached := reached.push name
          let some info := env.find? name | throwError "Missing project supplier {name}"
          for used in info.getUsedConstantsAsSet do pending := pending.push used
        else
          boundary := boundary.push name
    let required := if root == roots[0]! then #[
        `ImbalancedChen.actualSieveGap_eq_source] else if root == roots[1]! then #[
        roots[0]!, `ImbalancedChen.antitoneOn_actualSieveGap] else if root == roots[2]! then #[
        `ImbalancedChen.actualSieveGap_normalized_le_quadratic_tail,
        `ImbalancedChen.antitoneOn_square_mul_actualSieveGap] else if root == roots[3]! then #[
        roots[2]!,
        `ImbalancedChen.P2CompleteThirdTailIntegral.ideal_kernel_bound_exact_D10,
        `ImbalancedChen.OriginalThirdOrderedTailSourceOnly.originalNumericalTailMass_le_of_pointwise,
        `ImbalancedChen.OriginalThirdIdealRhoMarginSourceOnly.literal_ideal_original_tail_geometry,
        `ImbalancedChen.integral_actualExtendedThirdManuscriptKernel_eq_core] else if root == roots[4]! then #[
        `ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.original_manuscript_tail_integral_le_Tnew,
        `ImbalancedChen.actualSieveGap_normalized_at_ten_upper_dyadic_list,
        `ImbalancedChen.OriginalThirdTailNumericalScalarSourceOnly.original_ordered_tail_log_scalar_le_Tnew] else #[
        `ImbalancedChen.P2CompleteThirdTailIntegral.strictTailMass_le_cutoffEnvelope,
        `ImbalancedChen.P2CompleteThirdTailIntegral.cutoffEnvelope_tendsto_zero]
    for name in required do
      unless reached.contains name do throwError "Actual supplier absent from proof closure: {name}"
    let record := Json.mkObj [
      ("root", toJson root.toString),
      ("scope", toJson "transitive project declaration closure with non-project boundary recorded"),
      ("reached", toJson ((reached.qsort Name.lt).map Name.toString)),
      ("boundary", toJson ((boundary.qsort Name.lt).map Name.toString)),
      ("required", toJson (required.map Name.toString)),
      ("main_theorem_closure_claimed", toJson false)]
    liftIO <| IO.println s!"F033_CLOSURE {record.compress}"
  liftIO <| IO.println s!"F033_COUNT {names.size}"

#print axioms ImbalancedChen.P2CompleteThirdTailIntegral.normalized_gap_hasDerivAt_F033
#print axioms ImbalancedChen.P2CompleteThirdTailIntegral.normalized_gap_deriv_le_F033
#print axioms ImbalancedChen.P2CompleteThirdTailIntegral.normalized_gap_decay_F033
#print axioms ImbalancedChen.P2CompleteThirdTailIntegral.original_manuscript_tail_integral_le_exact_D10
#print axioms ImbalancedChen.P2CompleteThirdTailIntegral.original_manuscript_tail_integral_le_readable_cost
#print axioms ImbalancedChen.P2CompleteThirdTailIntegral.strictTailMass_tendsto_zero
