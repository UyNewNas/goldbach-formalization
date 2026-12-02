import ImbalancedChen.Part3ActualPositiveTestedKBoundary
import Lean

open Set MeasureTheory Complex
open P3NativePeriod64SamplingSourceOnly (D4)
open ImbalancedChen.Part3.ActualPositiveCosineProfile20261112 (profile testDiv)
open ImbalancedChen.Part3.ActualPositiveJRotationPair20261112 (rotated)
open ImbalancedChen.Part3.ActualPositiveTestedKBoundary20261112 (boundary)

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) (t : ℝ) :
    Integrable (fun q => rotated (2*I*(t:ℂ)) q * testDiv ell Y q)
      (volume.restrict (Ioi (0:ℝ))) ∧
    (∫ q in Ioi (0:ℝ), rotated (2*I*(t:ℂ)) q * testDiv ell Y q) =
      2 * ∫ u in Ioi (0:ℝ), Complex.cosh ((2*I*(t:ℂ))*(u:ℂ)) * profile ell hY u := by
  apply boundary (2*I*(t:ℂ)) _ ell hY
  by_cases ht : t = 0
  · left; simp [ht]
  · right; right
    constructor
    · simp [Complex.mul_re, Complex.mul_im]
    · simpa [Complex.mul_re, Complex.mul_im] using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ht

example (ell : D4 → ℤ) {Y a : ℝ} (hY : 0 < Y) (ha : 0 ≤ a) (hhalf : a < 1/2) :
    Integrable (fun q => rotated (2*(a:ℂ)) q * testDiv ell Y q)
      (volume.restrict (Ioi (0:ℝ))) ∧
    (∫ q in Ioi (0:ℝ), rotated (2*(a:ℂ)) q * testDiv ell Y q) =
      2 * ∫ u in Ioi (0:ℝ), Complex.cosh ((2*(a:ℂ))*(u:ℂ)) * profile ell hY u := by
  apply boundary (2*(a:ℂ)) _ ell hY
  by_cases haz : a=0
  · left; simp [haz]
  · right; left
    have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
    constructor
    · simp [Complex.mul_re, hpos]
    · simp [Complex.mul_re]
      linarith only [hhalf]

#print axioms ImbalancedChen.Part3.ActualPositiveTestedKBoundary20261112.boundary

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualPositiveTestedKBoundary20261112.boundary]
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
  liftIO <| IO.FS.writeFile "actual_positive_tested_k_boundary_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ACTUAL_POSITIVE_TESTED_K_BOUNDARY_GRAPH_WRITTEN nodes={nodes.size}"
