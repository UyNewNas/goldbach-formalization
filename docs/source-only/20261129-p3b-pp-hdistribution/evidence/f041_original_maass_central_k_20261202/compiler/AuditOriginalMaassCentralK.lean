import ImbalancedChen.Part3OriginalPositiveMaassCentralTransform
import Lean

open Set MeasureTheory ComplexOrderKBridgeSourceOnly
open ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#print axioms ComplexOrderKBridgeSourceOnly.complexOrderK_imaginary
#print axioms ImbalancedChen.Part3.ImaginaryOrderKExplicitMajorantSourceOnly.imaginaryOrderK_abs_le
#print axioms ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.KIntegral_eq_complexOrderK
#print axioms ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.KIntegral_integrable
#print axioms ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.plusTransform_zero
#print axioms ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.signedRegularTransform_zero

example (t q : ℝ) : complexOrderK (((2*t:ℝ):ℂ)*Complex.I) q =
    (((∫ u in Ioi (0:ℝ), Real.exp (-q*Real.cosh u)*Real.cos (2*t*u)):ℝ):ℂ) :=
  complexOrderK_imaginary t q

example (ell : D4 → ℤ) (Y : ℝ) :
    signedRegularTransform true ell Y 0 / (Real.cosh (Real.pi*0):ℂ) =
      8 * ∫ q in Ioi (0:ℝ), complexOrderK 0 q * (spectralTest ell Y q / (q:ℂ)) := by
  simpa [KIntegral_eq_complexOrderK] using signedRegularTransform_zero true ell Y

example (ell : D4 → ℤ) (Y : ℝ) :
    signedRegularTransform false ell Y 0 / (Real.cosh (Real.pi*0):ℂ) =
      -8 * orderDerivativeIntegral ell Y :=
  signedRegularTransform_zero false ell Y

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ComplexOrderKBridgeSourceOnly.complexOrderK_imaginary,
    `ImbalancedChen.Part3.ImaginaryOrderKExplicitMajorantSourceOnly.imaginaryOrderK_abs_le,
    `ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.KIntegral_eq_complexOrderK,
    `ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.KIntegral_integrable,
    `ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.plusTransform_zero,
    `ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110.signedRegularTransform_zero]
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
  liftIO <| IO.FS.writeFile "original_maass_central_k_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_MAASS_CENTRAL_K_GRAPH_WRITTEN nodes={nodes.size}"
