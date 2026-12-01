import ImbalancedChen.P1Full87ActualTaggedDensity
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit every declaration owned by the exact verified modules, including private and generated declarations. Record complete types and direct dependencies; fail on an unexpected transitive axiom or a missing required actual supplier. This is evidence about the named source-level density result, not a closed hUpper/hLower/main-theorem proof. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[
    `ImbalancedChen.P4AOriginalFourthFifthAffineProgramsCore,
    `ImbalancedChen.P4AOriginalCompleteSixthAffineProgramsCore,
    `ImbalancedChen.P4AFull87VariableSeedHistoryCore,
    `ImbalancedChen.P4AFull87NativeThirdProgramCore,
    `ImbalancedChen.P1Full87ActualNativeProgram,
    `ImbalancedChen.P2CanonicalWallPrefixCore,
    `ImbalancedChen.P4AUpperTaggedCanonicalGeometryCore,
    `ImbalancedChen.P4AFull87AffineGeometryCore,
    `ImbalancedChen.P4AUpperTaggedCanonicalSelectionCore,
    `ImbalancedChen.P4AUpperTaggedFirstPrefixDisagreementCore,
    `ImbalancedChen.P5PresievedRoughSlotAffineGatesCore,
    `ImbalancedChen.P1ActualMovingPrimeIntervalEnvelope,
    `ImbalancedChen.P4AFull87MarkedPrimePaymentCore,
    `ImbalancedChen.P4AFull87FiniteWallRateCore,
    `ImbalancedChen.P4AFull87PhysicalReserveFromRateCore,
    `ImbalancedChen.P4AFull87ActualAffineDeletionCore,
    `ImbalancedChen.P4AFull87OrdinaryAdmissionDeletionCore,
    `ImbalancedChen.P4AFull87NativeAdmissionFamiliesCore,
    `ImbalancedChen.P1Full87ActualCompilerPayment,
    `ImbalancedChen.P1Full87ActualTaggedDensity]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some idx => if modules.contains env.header.moduleNames[idx]! then names.push name else names
    | none => names
  let mut counts : Array (Name × Nat) := modules.map (·, 0)
  for name in names.qsort Name.lt do
    let some info := env.find? name | throwError "Missing inventoried declaration {name}"
    if info.isUnsafe then
      throwError "Unsafe declaration in the audited modules: {name}"
    if info.isAxiom then
      throwError "Unproved axiom declaration in the audited modules: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Forbidden transitive axiom {ax} in {name}"
    let idx := (env.getModuleIdxFor? name).get!
    let moduleName := env.header.moduleNames[idx]!
    counts := counts.map fun (m, count) => (m, if m == moduleName then count + 1 else count)
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient"
      | .axiomInfo _ => "axiom"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
    let type ← liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    let mut deps : Array String := #[]
    for used in info.getUsedConstantsAsSet do
      deps := deps.push used.toString
    let record := Json.mkObj [
      ("direct_dependencies", toJson deps),
      ("name", toJson name.toString),
      ("module", toJson moduleName.toString),
      ("kind", toJson kind),
      ("type", toJson type),
      ("axioms", toJson (axioms.map Name.toString))]
    liftIO <| IO.println s!"ACTUAL_DENSITY_AUDIT_DECL {record.compress}"
  for (m, count) in counts do
    unless count > 0 do
      throwError "Audited module has no declarations: {m}"
    let record := Json.mkObj [("module", toJson m.toString), ("count", toJson count)]
    liftIO <| IO.println s!"ACTUAL_DENSITY_AUDIT_MODULE {record.compress}"
  liftIO <| IO.println s!"ACTUAL_DENSITY_AUDIT_COUNT {names.size}"
  let root := `ImbalancedChen.P1Full87ActualTaggedDensity.exists_tagged_source_gain
  let owned := NameSet.ofArray names
  let mut pending := #[root]
  let mut seen : NameSet := {}
  let mut reached : Array Name := #[]
  let mut boundary : Array Name := #[]
  let mut steps := 0
  while !pending.isEmpty do
    steps := steps + 1
    if steps > 100000 then throwError "Bounded declaration closure did not finish"
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if owned.contains name then
        reached := reached.push name
        let some info := env.find? name | throwError "Missing closure declaration {name}"
        for used in info.getUsedConstantsAsSet do
          pending := pending.push used
      else
        boundary := boundary.push name
  let required := #[
    `ImbalancedChen.P1Full87ActualCompilerPayment.actual_rate,
    `ImbalancedChen.P1Full87ActualCompilerPayment.changed_seen,
    `ImbalancedChen.P1Full87ActualNativeProgram.complete_on_canonical_six,
    `ImbalancedChen.P4AFull87ActualAffineDeletion.flip_mem_covered,
    `ImbalancedChen.P4AFull87NativeAdmissionFamilies.native_seen,
    `ImbalancedChen.P4AFull87FiniteWallRate.exists_finite_rate,
    `ImbalancedChen.P4AFull87MarkedPrimePayment.exists_deletion_prime_bound,
    `ImbalancedChen.P4AFull87PhysicalReserveFromRate.choose_width]
  for name in required do
    unless reached.contains name do
      throwError "Required actual supplier absent from proof closure: {name}"
  let sourceBoundary := `ImbalancedChen.P1Full87ActualTaggedCoefficient.exists_tagged_source_gain_with_defect
  unless boundary.contains sourceBoundary do
    throwError "The existing same-coefficient density theorem is not used"
  let record := Json.mkObj [
    ("root", toJson root.toString),
    ("scope", toJson "transitive declaration closure within these20 verified modules; named prior suppliers retained at the boundary"),
    ("reached", toJson ((reached.qsort Name.lt).map Name.toString)),
    ("boundary", toJson ((boundary.qsort Name.lt).map Name.toString)),
    ("required", toJson (required.map Name.toString)),
    ("main_theorem_closure_claimed", toJson false)]
  liftIO <| IO.println s!"ACTUAL_DENSITY_PROOF_CLOSURE {record.compress}"
