import ImbalancedChen.Part3ActualPositiveCosineProfile
import Lean

open MeasureTheory
open ImbalancedChen.Part3.ActualPositiveCosineProfile20261112
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#print axioms ImbalancedChen.Part3.KFullLineFourierBridgeSourceOnly.fourier_even_eq_cosine
#print axioms ImbalancedChen.Part3.KFullLineFourierBridgeSourceOnly.cosine_integral_eq_half_fourier
#print axioms ImbalancedChen.Part3.ActualPositiveCosineProfile20261112.cosineTest_apply
#print axioms ImbalancedChen.Part3.ActualPositiveCosineProfile20261112.profile_apply
#print axioms ImbalancedChen.Part3.ActualPositiveCosineProfile20261112.weighted_profile_L1

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) (u : ℝ) :
    profile ell hY u = ∫ q in Set.Ioi (0 : ℝ),
      (Real.cos (q * Real.cosh u) : ℂ) * (spectralTest ell Y q / (q : ℂ)) := by
  exact (profile_apply ell hY u).trans (cosineTest_apply ell hY (Real.cosh u))

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    Integrable (fun u => Real.cosh u * ‖profile ell hY u‖) :=
  weighted_profile_L1 ell hY

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.KFullLineFourierBridgeSourceOnly.fourier_even_eq_cosine,
    `ImbalancedChen.Part3.KFullLineFourierBridgeSourceOnly.cosine_integral_eq_half_fourier,
    `ImbalancedChen.Part3.ActualPositiveCosineProfile20261112.cosineTest_apply,
    `ImbalancedChen.Part3.ActualPositiveCosineProfile20261112.profile_apply,
    `ImbalancedChen.Part3.ActualPositiveCosineProfile20261112.weighted_profile_L1]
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
  liftIO <| IO.FS.writeFile "actual_positive_cosine_profile_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ACTUAL_POSITIVE_COSINE_PROFILE_GRAPH_WRITTEN nodes={nodes.size}"
