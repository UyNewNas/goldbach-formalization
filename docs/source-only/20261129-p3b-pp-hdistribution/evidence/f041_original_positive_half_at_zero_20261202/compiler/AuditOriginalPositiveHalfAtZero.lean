import ImbalancedChen.Part3OriginalPositiveStripDiagonal
import Lean

open ImbalancedChen.Part3.OriginalPositiveStrip20261112 (h half_at_zero)
open ImbalancedChen.Part3.ActualPositiveHolomorphicDiagonal20261112 (diagonalMoment)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#print axioms ImbalancedChen.Part3.OriginalPositiveStrip20261112.smooth
#print axioms ImbalancedChen.Part3.OriginalPositiveStrip20261112.half_at_zero

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) (z p : ℕ) (b : ℤ) :
    (if z=1 ∧ (p:ℤ)=b then h ell Y 0/2 else 0) =
      (if z=1 ∧ (p:ℤ)=b then diagonalMoment 0 (spectralTest ell Y)/(2*(Real.pi:ℂ)) else 0) := by
  rw [half_at_zero ell hY]

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalPositiveStrip20261112.smooth,
    `ImbalancedChen.Part3.OriginalPositiveStrip20261112.half_at_zero]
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
  liftIO <| IO.FS.writeFile "original_positive_half_at_zero_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_POSITIVE_HALF_AT_ZERO_GRAPH_WRITTEN nodes={nodes.size}"
