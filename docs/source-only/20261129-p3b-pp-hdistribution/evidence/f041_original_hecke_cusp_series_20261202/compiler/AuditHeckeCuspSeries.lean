import ImbalancedChen.Part3OriginalHeckeCuspSeries
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open UpperHalfPlane ImbalancedChen.Part3
open OriginalHeckeCuspSeries20261112
open scoped MatrixGroups UpperHalfPlane

#print axioms OriginalHeckeCuspSeries20261112.freqPrice_summable
#print axioms OriginalHeckeCuspSeries20261112.transformed_continuous
#print axioms OriginalHeckeCuspSeries20261112.transformed_price
#print axioms OriginalHeckeCuspSeries20261112.layer_majorant
#print axioms OriginalHeckeCuspSeries20261112.series_continuous_above
#print axioms OriginalHeckeCuspSeries20261112.high_cusp_bound

example (N m : ℕ) [NeZero N] (hm : 0 < m) {H : ℝ} (hH : 0 < H) :
    ∃ b : ℕ+ × ℤ → ℝ, Summable b ∧ (∀ i, 0 ≤ b i) ∧
      ∀ (g : SL(2, ℤ)) (C : ℕ+) (n : ℤ) (w : ℍ), H ≤ w.im →
        ‖layer N 2 m g (C, n) (⟨0, le_rfl, zero_le_one⟩, w)‖ ≤ w.im⁻¹ * b (C, n) := by
  obtain ⟨b, hb, h0, hbound⟩ := layer_majorant N 2 m le_rfl hm hH
  refine ⟨b, hb, h0, ?_⟩
  intro g C n w hw
  have h := hbound g (C, n) (⟨0, le_rfl, zero_le_one⟩, w) hw
  have hexp : (1 - (↑(2 : ℕ) : ℝ)) = -1 := by norm_num
  simpa only [hexp, Real.rpow_neg_one] using h

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalHeckeCuspSeries20261112.freqPrice_summable,
    `ImbalancedChen.Part3.OriginalHeckeCuspSeries20261112.transformed_continuous,
    `ImbalancedChen.Part3.OriginalHeckeCuspSeries20261112.transformed_price,
    `ImbalancedChen.Part3.OriginalHeckeCuspSeries20261112.layer_majorant,
    `ImbalancedChen.Part3.OriginalHeckeCuspSeries20261112.series_continuous_above,
    `ImbalancedChen.Part3.OriginalHeckeCuspSeries20261112.high_cusp_bound]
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
  liftIO <| IO.FS.writeFile "hecke_cusp_series_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"HECKE_CUSP_SERIES_GRAPH_WRITTEN nodes={nodes.size}"
