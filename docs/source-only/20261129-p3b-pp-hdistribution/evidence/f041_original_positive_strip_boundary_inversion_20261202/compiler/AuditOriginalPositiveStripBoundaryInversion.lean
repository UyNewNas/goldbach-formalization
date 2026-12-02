import ImbalancedChen.Part3OriginalPositiveCosineInversion
import ImbalancedChen.Part3OriginalPositiveStripBoundary
import Lean

open MeasureTheory
open ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112 (B Q top)
open ImbalancedChen.Part3.OriginalPositiveCosineInversion20261112 (C cosine_inversion)
open ImbalancedChen.Part3.ActualPositiveCosineProfile20261112 (profile)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#print axioms ImbalancedChen.Part3.OriginalPositiveCosineInversion20261112.C_apply
#print axioms ImbalancedChen.Part3.OriginalPositiveCosineInversion20261112.C_even
#print axioms ImbalancedChen.Part3.OriginalPositiveCosineInversion20261112.cosine_inversion
#print axioms ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.B_entire
#print axioms ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.B_alternate
#print axioms ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.B_reflect
#print axioms ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.bottom
#print axioms ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.top
#print axioms ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.strip_bound

example (ell : D4 → ℤ) {Y q : ℝ} (hY : 0 < Y) (hq : 0 ≤ q) :
    (∫ s in Set.Ioi (0:ℝ), (Real.cos (q*s) : ℂ) * C ell hY s) =
      ((Real.pi / 2 : ℝ) : ℂ) * spectralTest ell Y q :=
  cosine_inversion ell hY hq

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) (w : ℝ) :
    B ell Y ((w : ℂ) + Real.pi * Complex.I) = profile ell hY w - Complex.I * Q ell Y w :=
  top ell hY w

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalPositiveCosineInversion20261112.C_apply,
    `ImbalancedChen.Part3.OriginalPositiveCosineInversion20261112.C_even,
    `ImbalancedChen.Part3.OriginalPositiveCosineInversion20261112.cosine_inversion,
    `ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.B_entire,
    `ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.B_alternate,
    `ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.B_reflect,
    `ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.bottom,
    `ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.top,
    `ImbalancedChen.Part3.OriginalPositiveStripBoundary20261112.strip_bound]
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
  liftIO <| IO.FS.writeFile "original_positive_strip_boundary_inversion_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_POSITIVE_STRIP_BOUNDARY_INVERSION_GRAPH_WRITTEN nodes={nodes.size}"
