import ImbalancedChen.Part3OriginalPositiveStripDensity
import ImbalancedChen.Part3OriginalPositiveQuarterContour
import ImbalancedChen.Part3OriginalPositiveLowCosine
import ImbalancedChen.Part3OriginalPositiveProjection
import Lean

open MeasureTheory
open ImbalancedChen.Part3.OriginalPositiveStrip20261112 (h)
open ImbalancedChen.Part3.OriginalPositiveStripDensity20261112 (h_jets)
open ImbalancedChen.Part3.OriginalPositiveQuarterContour20261112 (low high quarter)
open ImbalancedChen.Part3.OriginalPositiveJacobiAnger20261112 (oddOrder)
open ImbalancedChen.Part3.OriginalPositiveStripMoments20261112 (sign)
open ImbalancedChen.Part3.ActualPositiveHolomorphicWeights20261112 (intJ moment)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#print axioms ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.tail_deriv
#print axioms ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.tail_pos_bound
#print axioms ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.Q_deriv
#print axioms ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.h_formula
#print axioms ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.h_even
#print axioms ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.h_jets
#print axioms ImbalancedChen.Part3.OriginalPositiveQuarterContour20261112.quarter
#print axioms ImbalancedChen.Part3.OriginalPositiveLowCosine20261112.weight_sum
#print axioms ImbalancedChen.Part3.OriginalPositiveLowCosine20261112.cosine_coefficients
#print axioms ImbalancedChen.Part3.OriginalPositiveLowCosine20261112.low_integral
#print axioms ImbalancedChen.Part3.OriginalPositiveStrip20261112.original_projection

example (j : ℕ) : ((Real.pi/2:ℝ):ℂ)*intJ (2*j+1) 0 = (low j 0:ℂ)-sign j*(high j 0:ℂ) :=
  quarter j (by norm_num)

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℝ, ‖iteratedDeriv r (h ell Y) w‖ ≤ K * Real.exp (-|w|) :=
  h_jets ell hY r


example (ell : D4 → ℤ) {Y q : ℝ} (hY : 0 < Y) (hq : 0 ≤ q) :
    spectralTest ell Y q -
      (∑' j : ℕ, 2*((2*j+1:ℕ):ℂ)*moment (2*j+1) (spectralTest ell Y)*intJ (2*j+1) q) =
      ∫ w : ℝ, h ell Y w * (Real.cos (q * Real.cosh w) : ℂ) :=
  ImbalancedChen.Part3.OriginalPositiveStrip20261112.original_projection ell hY hq

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.tail_deriv,
    `ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.tail_pos_bound,
    `ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.Q_deriv,
    `ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.h_formula,
    `ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.h_even,
    `ImbalancedChen.Part3.OriginalPositiveStripDensity20261112.h_jets,
    `ImbalancedChen.Part3.OriginalPositiveQuarterContour20261112.quarter,
    `ImbalancedChen.Part3.OriginalPositiveLowCosine20261112.weight_sum,
    `ImbalancedChen.Part3.OriginalPositiveLowCosine20261112.cosine_coefficients,
    `ImbalancedChen.Part3.OriginalPositiveLowCosine20261112.low_integral,
    `ImbalancedChen.Part3.OriginalPositiveStrip20261112.original_projection]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      ((`ImbalancedChen).isPrefixOf env.header.moduleNames[i]! ||
       (`MathlibNt).isPrefixOf env.header.moduleNames[i]!)
  let nameList := fun (ns : Array Name) => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let owner := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!) |>.getD env.header.mainModule
    nodes := nodes.push (Json.mkObj [("name", Json.str n.toString),
      ("module", Json.str owner.toString), ("type_constants", nameList ts),
      ("proof_value_constants", nameList vs)])
    for dep in ts ++ vs do
      if tracked dep && !seen.contains dep then pending := pending.push dep
  liftIO <| IO.FS.writeFile "original_positive_projection_full_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_POSITIVE_PROJECTION_FULL_GRAPH_WRITTEN nodes={nodes.size}"
