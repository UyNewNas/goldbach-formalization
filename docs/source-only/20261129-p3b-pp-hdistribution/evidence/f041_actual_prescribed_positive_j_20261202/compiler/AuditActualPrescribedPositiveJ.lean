import ImbalancedChen.Part3ActualPrescribedPositiveJ
import Lean

open Set MeasureTheory Complex FourierTransform
open scoped FourierTransform
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open ImbalancedChen.Part3.ActualPositiveCosineProfile20261112 (profile testDiv)
open ImbalancedChen.Part3.ActualJLocalOrderHolomorphic20261026a (actualJOrderDerivative)
open ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112
open ImbalancedChen.Part3.KHeightSchwartzP3SourceOnly

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) (t : ℝ) :
    positiveWeight (spectralTest ell Y) t =
      (4 : ℂ) * 𝓕 (profile ell hY : ℝ → ℂ) (t / Real.pi) := by
  rw [(regular_transform ell hY t).2]
  change (4 : ℂ) * ((𝓕 (profile ell hY) : SchwartzMap ℝ ℂ) : ℝ → ℂ)
    (heightFrequencyEquiv t) = _
  rw [SchwartzMap.fourier_coe, heightFrequencyEquiv_apply]

example (ell : D4 → ℤ) {Y a : ℝ} (hY : 0 < Y) (ha : 0 ≤ a) (hhalf : a < 1/2) :
    exceptionalWeight (spectralTest ell Y) a =
      8 * ∫ u in Ioi (0 : ℝ), (Real.cosh (2 * a * u) : ℂ) * profile ell hY u :=
  (exceptional_transform ell hY ha hhalf).2

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    positiveWeight (spectralTest ell Y) 0 =
      -8 * ∫ q in Ioi (0 : ℝ), actualJOrderDerivative 0 q * testDiv ell Y q :=
  zero_weight ell hY

#print axioms ImbalancedChen.Part3.KHeightSchwartzP3SourceOnly.heightFrequencyEquiv_apply
#print axioms ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112.regular_transform
#print axioms ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112.exceptional_transform
#print axioms ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112.zero_weight
#print axioms ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112.fixed_regular_decay

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.KHeightSchwartzP3SourceOnly.heightFrequencyEquiv_apply,
    `ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112.regular_transform,
    `ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112.exceptional_transform,
    `ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112.zero_weight,
    `ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112.fixed_regular_decay]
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
  liftIO <| IO.FS.writeFile "actual_prescribed_positive_j_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ACTUAL_PRESCRIBED_POSITIVE_J_GRAPH_WRITTEN nodes={nodes.size}"
