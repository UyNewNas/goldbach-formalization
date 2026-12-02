import ImbalancedChen.Part3OriginalPeterssonFourierFactors
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
open ImbalancedChen.Part3
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open NativeHolomorphicFourierNormalization20261102s
open OriginalHolomorphicCuspFrames20261110
open OriginalPeterssonPretrace20261112 (mass mass_integral)
open OriginalPeterssonNormalization20261112

#print axioms native_holomorphic_fourier_integral
#print axioms frame_holomorphic_fourier_integral
#print axioms frame_holomorphic_expansion
#print axioms two_actual_frames
#print axioms sieveCoeff_eq_scaled_R
#print axioms mass_integral
#print axioms frame_qExpansion_eq_scaled_R
#print axioms normalization_factor

example (N j m n : ℕ) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n)
    (f : CuspForm (levelGroup N) (2*((j+1 : ℕ) : ℤ))) :
    (qExpansion 1 (frameForm N hN (j+1) f 1)).coeff m =
      (coefficientScale j m : ℂ) * frameR N hN (j+1) f 1 m ∧
    (qExpansion 1 (frameForm N hN (j+1) f cuspOneMatrix)).coeff n =
      (coefficientScale j n : ℂ) * frameR N hN (j+1) f cuspOneMatrix n :=
  ⟨frame_qExpansion_eq_scaled_R N hN j f 1 hm,
   frame_qExpansion_eq_scaled_R N hN j f cuspOneMatrix hn⟩

example {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (Real.sqrt m / Real.sqrt n) * mass 1 m *
      (coefficientScale 0 m * coefficientScale 0 n) = 4 * Real.pi := by
  simpa using normalization_factor (j := 0) hm hn

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.NativeHolomorphicFourierNormalization20261102s.native_holomorphic_fourier_integral,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.frame_holomorphic_fourier_integral,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.frame_holomorphic_expansion,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.two_actual_frames,
    `ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110.sieveCoeff_eq_scaled_R,
    `ImbalancedChen.Part3.OriginalPeterssonPretrace20261112.mass_integral,
    `ImbalancedChen.Part3.OriginalPeterssonNormalization20261112.frame_qExpansion_eq_scaled_R,
    `ImbalancedChen.Part3.OriginalPeterssonNormalization20261112.normalization_factor]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      (`ImbalancedChen).isPrefixOf env.header.moduleNames[i]!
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
  liftIO <| IO.FS.writeFile "petersson_normalization_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"PETERSSON_NORMALIZATION_GRAPH_WRITTEN nodes={nodes.size}"
