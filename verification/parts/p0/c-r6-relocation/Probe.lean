import ImbalancedChen.FinitePrimeGeometryCore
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
    `ImbalancedChen.historicalUpperFive_cube_tests_iff_log,
    `ImbalancedChen.HistoricalPrefixCapData.level3_on_fifth_cell,
    `ImbalancedChen.HistoricalPrefixCapData.level3_tuple_on_fifth_cell,
    `ImbalancedChen.HistoricalPrefixCapData.level3_on_fifth_cell._proof_1]
  for name in names do
    let some info := env.find? name | throwError "R6 relocation: missing {name}"
    let some idx := env.getModuleIdxFor? name | throwError "R6 relocation: no owner for {name}"
    if info.isUnsafe || info.isAxiom then
      throwError "R6 relocation: unsafe or axiom {name}"
    let owner := env.header.moduleNames[idx]!
    let axioms ← collectAxioms name
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "R6 relocation: forbidden axiom {ax} in {name}"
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
      throwError "R6 relocation: truncated type for {name}"
    let row := Json.mkObj [("name", toJson name.toString), ("owner", toJson owner.toString),
      ("kind", toJson kind), ("type", toJson ty), ("axioms", toJson (axioms.map Name.toString))]
    liftIO <| IO.println s!"R6_RELOCATION {row.compress}"
