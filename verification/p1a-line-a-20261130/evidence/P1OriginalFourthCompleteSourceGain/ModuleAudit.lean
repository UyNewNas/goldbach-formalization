import ImbalancedChen.P1OriginalFourthCompleteSourceGain
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the full fourth source and corrected source suppliers, including private and generated declarations.
The declaration walk follows their actual transitive project suppliers.
This is a local arithmetic-source closure, not hUpper or the main theorem. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let modules := #[
    `ImbalancedChen.P1OriginalVariableFourthFullSourceActivation,
    `ImbalancedChen.P1OriginalVariableFourthActiveOnly,
    `ImbalancedChen.P1OriginalVariableFourthFullActivePositiveLimit,
    `ImbalancedChen.P1OriginalFourthCompleteSourceGain]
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
    liftIO <| IO.println s!"FULL_FOURTH_DECL {record.compress}"
  for (m, count) in counts do
    unless count > 0 do throwError "Audited module has no declarations: {m}"
    liftIO <| IO.println s!"FULL_FOURTH_MODULE {m} {count}"
  let roots := #[
    `ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.original_literalResidual_zero_below_cutoff,
    `ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.tendsto_originalFourthFullNormalizedSaving_F026,
    `ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.exists_originalFourthFullNormalizedSaving_gain]
  let commonRequired := #[
    `ImbalancedChen.P1OriginalFourthArchiveWireSource.originalRows4,
    `ImbalancedChen.P1OriginalFourthArchiveWireSource.originalAdmission4,
    `ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.original_eligible_coordinates_lower]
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
    let required := commonRequired ++ (if root == roots[0]! then #[] else #[
      roots[0]!,
      `ImbalancedChen.P1OriginalCoarseFourthResidual.actualHistoricalFourthSaving_eq_literalTupleSum]) ++
      (if root == roots[1]! then #[
        `ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.original_refinedBranchIntegral_eq_full,
        `ImbalancedChen.P1OriginalVariableFourthFullActivePositiveLimit.tendsto_full_positive_original_correction,
        `ImbalancedChen.P1OriginalFourthArchiveSeed.archiveSeedDensity]
      else if root == roots[2]! then #[
        `ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.exists_first1500_actual_trimmed_residual_gain,
        `ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.eventually_originalFourthFull_ge_trim_sub,
        `ImbalancedChen.P1OriginalVariableFourthBoundedSourceLimit.exists_tuplePlus_bounded_levels_threshold,
        `ImbalancedChen.tendsto_actualPrimeBoxMass] else #[])
    for name in required do
      unless reached.contains name do throwError "Actual supplier absent from proof closure: {name}"
    let record := Json.mkObj [
      ("root", toJson root.toString),
      ("scope", toJson "transitive project declaration closure with non-project boundary recorded"),
      ("reached", toJson ((reached.qsort Name.lt).map Name.toString)),
      ("boundary", toJson ((boundary.qsort Name.lt).map Name.toString)),
      ("required", toJson (required.map Name.toString)),
      ("main_theorem_closure_claimed", toJson false)]
    liftIO <| IO.println s!"FULL_FOURTH_CLOSURE {record.compress}"
  liftIO <| IO.println s!"FULL_FOURTH_COUNT {names.size}"

#print axioms ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.original_literalResidual_zero_below_cutoff
#print axioms ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.tendsto_originalFourthFullNormalizedSaving_F026
#print axioms ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh.exists_originalFourthFullNormalizedSaving_gain
