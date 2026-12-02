import ImbalancedChen.P3BActualSmoothProjectedOrderWords
import ImbalancedChen.P5LiteralHeathBrownOccurrenceWords
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option pp.proofs false

open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ImbalancedChen.Part3
open ImbalancedChen.P3BActualSmoothProjectedCharts ImbalancedChen.P3BActualSmoothProjectedOrderWords

/-- The frozen equation with its real original-group cutoff, displayed
without folding the three signed terms into the definition. -/
example (R : ℝ) (n : ℕ) (hR : 0 ≤ R) (hn : (n : ℝ) ≤ 2*R) :
    let Z := (2*R)^(1/3 : ℝ)
    let muZ := heathBrownTruncatedMoebius Z
    Λ n = 3 * (muZ * ArithmeticFunction.log) n -
      3 * (muZ^2 * (ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n +
      (muZ^3 * (ζ : ArithmeticFunction ℝ)^2 * ArithmeticFunction.log) n := by
  simpa only [heathBrownThree] using (heathBrown_three_at_original_scale hR hn)

/-- The same cutoff is verified pointwise on the original smooth group
window; the coefficient identity adds no coupled group truncation. -/
example (R : ℝ) (n : ℕ) (hR : 0 ≤ R) (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, w n ≠ 0 → (n : ℝ) ≤ 2*R) :
    let Z := (2*R)^(1/3 : ℝ)
    let muZ := heathBrownTruncatedMoebius Z
    w n * Λ n = w n * (3 * (muZ * ArithmeticFunction.log) n -
      3 * (muZ^2 * (ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n +
      (muZ^3 * (ζ : ArithmeticFunction ℝ)^2 * ArithmeticFunction.log) n) := by
  simpa only [heathBrownThree] using (heathBrown_three_windowed hR w hw n)

#check @heathBrownTruncatedMoebius_apply
#check @heathBrown_three_at_original_scale
#check @heathBrown_three_windowed
#check @primeProductSignedError_eq_heathBrownOrders_sub_properPower
#check @ImbalancedChen.P5Z.LiteralHeathBrownOccurrenceWords.literal_order_three_identity
#check @eventually_primeProductSignedError_eq_projected_heathBrown_charts
#check @projectedChartOrderMass_eq_sum_rough_order_words

#print axioms heathBrown_three_at_original_scale
#print axioms heathBrown_three_windowed
#print axioms primeProductSignedError_eq_heathBrownOrders_sub_properPower
#print axioms ImbalancedChen.P5Z.LiteralHeathBrownOccurrenceWords.literal_order_three_identity
#print axioms eventually_primeProductSignedError_eq_projected_heathBrown_charts
#print axioms projectedChartOrderMass_eq_sum_rough_order_words

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.heathBrown_three_at_original_scale,
    `ImbalancedChen.Part3.heathBrown_three_windowed,
    `ImbalancedChen.Part3.primeProductSignedError_eq_heathBrownOrders_sub_properPower,
    `ImbalancedChen.P5Z.LiteralHeathBrownOccurrenceWords.literal_order_three_identity,
    `ImbalancedChen.P3BActualSmoothProjectedCharts.eventually_primeProductSignedError_eq_projected_heathBrown_charts,
    `ImbalancedChen.P3BActualSmoothProjectedOrderWords.projectedChartOrderMass_eq_sum_rough_order_words]
  let projectName := fun n : Name =>
    (`ImbalancedChen).isPrefixOf n ||
      (env.getModuleIdxFor? n).any fun idx => (`ImbalancedChen).isPrefixOf env.header.moduleNames[idx]!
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
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f042_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F042_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
