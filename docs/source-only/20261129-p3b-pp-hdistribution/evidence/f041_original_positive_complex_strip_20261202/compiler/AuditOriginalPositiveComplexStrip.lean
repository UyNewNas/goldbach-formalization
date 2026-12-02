import ImbalancedChen.Part3OriginalPositiveStrip
import Lean

open MeasureTheory
open ImbalancedChen.Part3.OriginalPositiveStrip20261112
open ImbalancedChen.Part3.ActualPositiveCosineProfile20261112 (profile)
open P3NativePeriod64SamplingSourceOnly (D4)

#print axioms ImbalancedChen.Part3.OriginalPositiveStripContour20261112.horizontal
#print axioms ImbalancedChen.Part3.OriginalPositiveStripContour20261112.angular_L1
#print axioms ImbalancedChen.Part3.OriginalPositiveStripContour20261112.angular_derivative
#print axioms ImbalancedChen.Part3.OriginalPositiveStrip20261112.hhat_L1
#print axioms ImbalancedChen.Part3.OriginalPositiveStrip20261112.complex_strip
#print axioms ImbalancedChen.Part3.OriginalPositiveStrip20261112.zero_mass

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) {ξ : ℂ} (hξ : |ξ.im| < 1) :
    (∫ w : ℝ, h ell Y w * Complex.exp (-(Complex.I * ξ * (w : ℂ)))) =
      (ξ / (Real.pi : ℂ)) * Complex.tanh ((Real.pi : ℂ) * ξ / 2) *
        ∫ w : ℝ, profile ell hY w * Complex.exp (-(Complex.I * ξ * (w : ℂ))) :=
  complex_strip ell hY hξ

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    (∫ w : ℝ, h ell Y w) = 0 := zero_mass ell hY

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalPositiveStripContour20261112.horizontal,
    `ImbalancedChen.Part3.OriginalPositiveStripContour20261112.angular_L1,
    `ImbalancedChen.Part3.OriginalPositiveStripContour20261112.angular_derivative,
    `ImbalancedChen.Part3.OriginalPositiveStrip20261112.hhat_L1,
    `ImbalancedChen.Part3.OriginalPositiveStrip20261112.complex_strip,
    `ImbalancedChen.Part3.OriginalPositiveStrip20261112.zero_mass]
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
  liftIO <| IO.FS.writeFile "original_positive_complex_strip_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_POSITIVE_COMPLEX_STRIP_GRAPH_WRITTEN nodes={nodes.size}"
