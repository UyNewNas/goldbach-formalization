import ImbalancedChen.Part3OriginalPositiveStripMoments
import Lean

open ImbalancedChen.Part3.OriginalPositiveStripMoments20261112
open ImbalancedChen.Part3.OriginalPositiveJacobiAnger20261112 (oddOrder)
open ImbalancedChen.Part3.ActualPositiveHolomorphicWeights20261112 (moment)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#print axioms ImbalancedChen.Part3.OriginalPositiveStripMoments20261112.summable_coeff
#print axioms ImbalancedChen.Part3.OriginalPositiveStripMoments20261112.integrate_odd
#print axioms ImbalancedChen.Part3.OriginalPositiveStripMoments20261112.series_deriv
#print axioms ImbalancedChen.Part3.OriginalPositiveStripMoments20261112.series_norm

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) (z : ℂ) :
    HasDerivAt (series ell Y) (∑' j : ℕ,
      ((-1 : ℂ)^j * moment (2*j+1) (spectralTest ell Y)) *
      (-((2*j+1 : ℕ) : ℂ) * Complex.exp (-((2*j+1 : ℕ) : ℂ) * z))) z :=
  series_deriv ell hY z

example : Function.Injective (fun j : ℕ => 2*j+1) := odd_injective

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalPositiveStripMoments20261112.summable_coeff,
    `ImbalancedChen.Part3.OriginalPositiveStripMoments20261112.integrate_odd,
    `ImbalancedChen.Part3.OriginalPositiveStripMoments20261112.series_deriv,
    `ImbalancedChen.Part3.OriginalPositiveStripMoments20261112.series_norm]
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
  liftIO <| IO.FS.writeFile "original_positive_strip_moments_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_POSITIVE_STRIP_MOMENTS_GRAPH_WRITTEN nodes={nodes.size}"
