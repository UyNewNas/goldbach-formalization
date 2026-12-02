import ImbalancedChen.Part3OriginalMaassCentralNegativeB15
import Lean

open ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110
open ImbalancedChen.Part3.ActualOppositeBesselTransform20261112 (kTransform)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#print axioms ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.KIntegral_eq_b15_kTransform

example (ell : D4 → ℤ) (Y : ℝ) :
    signedRegularTransform true ell Y 0 / (Real.cosh (Real.pi * 0) : ℂ) =
      8 * kTransform (0 : ℂ) (spectralTest ell Y) := by
  simpa [KIntegral_eq_b15_kTransform] using signedRegularTransform_zero true ell Y

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.KIntegral_eq_b15_kTransform]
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
  liftIO <| IO.FS.writeFile "original_maass_negative_b15_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_MAASS_NEGATIVE_B15_GRAPH_WRITTEN nodes={nodes.size}"
