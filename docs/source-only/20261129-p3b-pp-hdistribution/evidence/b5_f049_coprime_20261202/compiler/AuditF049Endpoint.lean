import ImbalancedChen.RealHalfProductMassEndpoint
import Lean

/- Verification commands only. No new mathematical declarations or assumptions. -/
set_option pp.universes false
set_option pp.proofs false

#check @ImbalancedChen.halfProduct_integral
#check @ImbalancedChen.realHalfProductPairs_card_eq
#check @ImbalancedChen.realHalfProduct_primeCounting_asymptotic_real
#check @ImbalancedChen.tendsto_realPrimeReciprocalLogIntervalSum_halfProduct
#check @ImbalancedChen.tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers

#print axioms ImbalancedChen.halfProduct_integral
#print axioms ImbalancedChen.realHalfProductPairs_card_eq
#print axioms ImbalancedChen.realHalfProduct_primeCounting_asymptotic_real
#print axioms ImbalancedChen.tendsto_realPrimeReciprocalLogIntervalSum_halfProduct
#print axioms ImbalancedChen.tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers

#check @ImbalancedChen.tendsto_realHalfProductSource_strict_manuscriptCutoff_mass_of_suppliers
#print axioms ImbalancedChen.realHalfProductSource_filter_lt_eq_erase
#print axioms ImbalancedChen.realHalfProductSource_strict_endpoint_error
#print axioms ImbalancedChen.tendsto_realHalfProductSource_strict_manuscriptCutoff_mass_of_suppliers

open ImbalancedChen MeasureTheory
example {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (∫ _y in (0 : ℝ)..1, ∫ u in (b / (1 + b))..(1 / 2 : ℝ),
      1 / (u * (1 - u))) = Real.log (1 / b) := by
  rw [halfProduct_integral hb hb1]
  simp

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.tendsto_realHalfProductSource_strict_manuscriptCutoff_mass_of_suppliers,
    `ImbalancedChen.halfProduct_integral,
    `ImbalancedChen.realHalfProductPairs_card_eq,
    `ImbalancedChen.tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers]
  let projectName := fun n : Name =>
    (`ImbalancedChen).isPrefixOf n || n.toString.startsWith "_private.ImbalancedChen."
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
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Project declarations recursively expanded through separate type and proof-value edges; imported external declarations are recorded boundary leaves."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f049_endpoint_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F049_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
