import ImbalancedChen.Part3ActualPhysicalKNonzeroAnchor
import Lean

open Set Filter Complex
open ImbalancedChen.Part3.ActualPhysicalKJets20261026b
open ImbalancedChen.Part3.ActualPhysicalKNonzeroAnchor20261026b

example (s : ℂ) {n : ℤ} (hn : n ≠ 0) (Y : ℝ) :
    ∃ y : ℝ, max 1 Y < y ∧ physicalK (s - 1/2) (2*Real.pi*|(n:ℝ)|) y ≠ 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hp : 0 < |(n : ℝ)| := abs_pos.mpr hnR
  exact physicalK_nonzero_anchor (s - 1/2) (by positivity) Y

example (s : ℂ) {n : ℤ} (hn : n ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ physicalK (s - 1/2) (2*Real.pi*|(n:ℝ)|) y ≠ 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hp : 0 < |(n : ℝ)| := abs_pos.mpr hnR
  obtain ⟨y, hy, hyK⟩ := physicalK_nonzero_anchor (s - 1/2)
    (show 0 < 2*Real.pi*|(n:ℝ)| by positivity) 0
  exact ⟨y, zero_lt_one.trans ((le_max_left (1 : ℝ) 0).trans_lt hy), hyK⟩

#print axioms ImbalancedChen.Part3.ComplexOrderKLargeArgument20261025a.scaledKernel_norm_le_gaussian
#print axioms ImbalancedChen.Part3.ComplexOrderKLargeArgument20261025a.complexOrderK_large_argument
#print axioms ImbalancedChen.Part3.ActualPhysicalKNonzeroAnchor20261026b.complexOrderK_eventually_ne_zero
#print axioms ImbalancedChen.Part3.ActualPhysicalKNonzeroAnchor20261026b.physicalK_nonzero_anchor

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ComplexOrderKLargeArgument20261025a.scaledKernel_norm_le_gaussian,
    `ImbalancedChen.Part3.ComplexOrderKLargeArgument20261025a.complexOrderK_large_argument,
    `ImbalancedChen.Part3.ActualPhysicalKNonzeroAnchor20261026b.complexOrderK_eventually_ne_zero,
    `ImbalancedChen.Part3.ActualPhysicalKNonzeroAnchor20261026b.physicalK_nonzero_anchor]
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
  liftIO <| IO.FS.writeFile "actual_physical_k_nonzero_anchor_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ACTUAL_PHYSICAL_K_NONZERO_ANCHOR_GRAPH_WRITTEN nodes={nodes.size}"
