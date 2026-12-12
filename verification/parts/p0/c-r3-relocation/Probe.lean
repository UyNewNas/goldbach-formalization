import ImbalancedChen.HistoricalPrefixCertificate
import Lean.Util.CollectAxioms

/- Independent relocation diagnostic; no Round 3 or Round 6 credit. -/
set_option pp.all true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names : Array Name := #[
    `ImbalancedChen.HistoricalPrefixCapData,
    `ImbalancedChen.historicalPrefixLookup,
    `ImbalancedChen.historicalPrefixLookup_on_any_cell,
    `ImbalancedChen.historicalPrefixLookup_on_cell,
    `ImbalancedChen.historicalPrefixLookup_outside,
    `ImbalancedChen.historicalPrefixProject,
    `ImbalancedChen.mem_logPrimeMeshCell_historicalPrefixProject,
    `ImbalancedChen.primeHistoryLogCoordinates_eq_historicalPrefixProject,
    `ImbalancedChen.HistoricalPrefixCapData._sizeOf_1,
    `ImbalancedChen.HistoricalPrefixCapData._sizeOf_inst,
    `ImbalancedChen.HistoricalPrefixCapData.a,
    `ImbalancedChen.HistoricalPrefixCapData.b,
    `ImbalancedChen.HistoricalPrefixCapData.cap3,
    `ImbalancedChen.HistoricalPrefixCapData.cap4,
    `ImbalancedChen.HistoricalPrefixCapData.cap5,
    `ImbalancedChen.HistoricalPrefixCapData.casesOn,
    `ImbalancedChen.HistoricalPrefixCapData.cell3,
    `ImbalancedChen.HistoricalPrefixCapData.cells3,
    `ImbalancedChen.HistoricalPrefixCapData.cells4,
    `ImbalancedChen.HistoricalPrefixCapData.cells5,
    `ImbalancedChen.HistoricalPrefixCapData.ctorIdx,
    `ImbalancedChen.HistoricalPrefixCapData.exponent3,
    `ImbalancedChen.HistoricalPrefixCapData.exponent3_on_cell,
    `ImbalancedChen.HistoricalPrefixCapData.level3,
    `ImbalancedChen.HistoricalPrefixCapData.m,
    `ImbalancedChen.HistoricalPrefixCapData.mk,
    `ImbalancedChen.HistoricalPrefixCapData.noConfusion,
    `ImbalancedChen.HistoricalPrefixCapData.noConfusionType,
    `ImbalancedChen.HistoricalPrefixCapData.old,
    `ImbalancedChen.HistoricalPrefixCapData.rec,
    `ImbalancedChen.HistoricalPrefixCapData.recOn,
    `ImbalancedChen.HistoricalPrefixCapData.upperThirdPolicy,
    `ImbalancedChen.historicalPrefixProject.congr_simp,
    `ImbalancedChen.historicalPrefixProject.eq_1,
    `ImbalancedChen.HistoricalPrefixCapData.mk._flat_ctor,
    `ImbalancedChen.HistoricalPrefixCapData.mk.inj,
    `ImbalancedChen.HistoricalPrefixCapData.mk.injEq,
    `ImbalancedChen.HistoricalPrefixCapData.mk.noConfusion,
    `ImbalancedChen.HistoricalPrefixCapData.mk.sizeOf_spec]
  for name in names do
    let some info := env.find? name | throwError "R3 relocation: missing {name}"
    let some idx := env.getModuleIdxFor? name | throwError "R3 relocation: no owner for {name}"
    if info.isUnsafe || info.isAxiom then
      throwError "R3 relocation: unsafe or axiom {name}"
    let owner := env.header.moduleNames[idx]!
    let axioms ← collectAxioms name
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "R3 relocation: forbidden axiom {ax} in {name}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient"
      | .axiomInfo _ => "axiom"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
    let ty ← liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    if ty.contains '⋯' then
      throwError "R3 relocation: truncated type for {name}"
    let row := Json.mkObj [("name", toJson name.toString), ("owner", toJson owner.toString),
      ("kind", toJson kind), ("type", toJson ty), ("axioms", toJson (axioms.map Name.toString))]
    liftIO <| IO.println s!"R3_RELOCATION {row.compress}"
