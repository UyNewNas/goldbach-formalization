import ImbalancedChen.HistoricalUpperFiveCellGeometry
import Lean.Util.CollectAxioms
import Lean.Util.ReplaceExpr

/- This diagnostic preserves, rather than normalizes away, the historical type. -/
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
  let name := `ImbalancedChen.HistoricalPrefixCapData.level3_tuple_on_fifth_cell
  let old := `ImbalancedChen.HistoricalPrefixCapData.fifthParentGateBounds._proof_1
  let new := `ImbalancedChen.HistoricalPrefixCapData.level3_tuple_on_fifth_cell._proof_1
  let some info := env.find? name | throwError "Missing moved theorem {name}"
  let some oldInfo := env.find? old | throwError "Exact historical helper absent: {old}"
  let some newInfo := env.find? new | throwError "Exact current helper absent: {new}"
  for helper in #[oldInfo, newInfo] do
    if helper.isAxiom || helper.isUnsafe then
      throwError "Helper is not a safe proved declaration: {helper.name}"
    for ax in ← collectAxioms helper.name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Helper {helper.name} has forbidden axiom {ax}"
  let historical := info.type.replace fun e =>
    match e with
    | .const n lvls => if n == new then some (.const old lvls) else none
    | _ => none
  let (histPrinted, currentPrinted, oldPrinted, newPrinted) ← liftTermElabM do
    let required ← Term.elabType (← `((¬ ((3 : Nat) ≤ 5)) → False))
    unless ← Meta.isDefEq oldInfo.type required do
      throwError "Historical helper's proposition differs"
    unless ← Meta.isDefEq newInfo.type required do
      throwError "Current helper's proposition differs"
    unless ← Meta.isDefEq historical info.type do
      throwError "Types are not definitionally equal"
    return ((← Meta.ppExpr historical).pretty, (← Meta.ppExpr info.type).pretty,
      (← Meta.ppExpr oldInfo.type).pretty, (← Meta.ppExpr newInfo.type).pretty)
  let replay := `R6ProofReferenceDiagnostic.historicalTypeAscription
  liftCoreM <| Lean.addDecl (.thmDecl {
    name := replay, levelParams := info.levelParams, type := historical,
    value := .const name (info.levelParams.map Level.param) })
  let text := Json.mkObj [("historical_ascribed_type", toJson histPrinted),
    ("current_type", toJson currentPrinted), ("old_helper_type", toJson oldPrinted),
    ("new_helper_type", toJson newPrinted)]
  liftIO <| IO.println s!"R6_DEFEQ {text.compress}"

#print axioms R6ProofReferenceDiagnostic.historicalTypeAscription
