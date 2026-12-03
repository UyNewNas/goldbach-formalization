import ImbalancedChen.P3BActualTaggedPhysicalCut
import Lean

open ImbalancedChen ImbalancedChen.Part3 Finset
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P5Z.HBRightClosedDyadicRoles
open ImbalancedChen.P3BActualTaggedUnitSlots ImbalancedChen.P3BActualTaggedGroupTensor
open ImbalancedChen.P3BActualTaggedPhysicalCut ImbalancedChen.P4AExactModulusLogCut
open ImbalancedChen.P5Z.ActualCompactWeightedSlots ImbalancedChen.Part3.MarkedWholeBoxTensor
open ImbalancedChen.Part3.ActualWThreeCapacityRun (wp)
open scoped Classical BigOperators
open private groupSupport_rough from ImbalancedChen.P3BMarkedWholeBoxTensor
open private group_ceiling from ImbalancedChen.P3BActualCompactWeightedSlots

private noncomputable def labelUpper (N : ℕ) (tau : ℝ) (key : Key) (i : Fin (word key).length) : ℕ :=
  actualPrimeFineLabelIntegerUpper N tau ((word key).get i)

example {K cap : ℕ} {b trim width ζ w z tau L : ℝ} (s : Row K b trim width ζ)
    (owner : Block) (hN : 2 ≤ s.N) (tag : ℕ → List Bool) (key : Key)
    (J₁ J₂ J₃ : List (Fin (word key).length))
    (hE₁ : wp (fun i => (labelUpper s.N tau key i : ℝ)) J₁ ≤ s.N)
    (hE₂ : wp (fun i => (labelUpper s.N tau key i : ℝ)) J₂ ≤ s.N)
    (hE₃ : L * wp (fun i => (labelUpper s.N tau key i : ℝ)) J₃ ≤ s.N) :
    let d := s.ownerAtom owner
    let B := indexedBins s.N tau w key
    let g₀ : Fin (word key).length → ℕ → ℂ := fun _ _ => 1
    let S₁ := groupSupport B J₁
    let S₂ := groupSupport B J₂
    let S₃ := attachedGroupSupport B J₃ s.N cap w
    let γ₁ := coefficient B g₀ J₁
    let γ₂ := coefficient B g₀ J₂
    let γ₃ := attachedCoefficient B g₀ J₃ s.N cap w L (word key).length
    let history := tagAtPhysical s.N cap w z tag key.1
    ∃ c : ZMod (period 3 (s.N^3)) → ℂ,
      (∑ r, ‖c r‖) ≤ 2 + Real.log 8 + 9*Real.log s.N ∧
      ∃ g : ZMod (period 3 (s.N^3)) → Fin 3 → ℕ → ℂ,
        (∀ r i q, ‖g r i q‖ = 1) ∧
        (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ e ∈ S₃, γ₁ a * γ₂ b * γ₃ e *
          (if history (a*b*e) ∧ (s.N : ℝ)^(21/100:ℝ) < (↑(a*b*e):ℝ) ∧
            (∀ j, ¬unitSlotLegal s.N ζ d j (a*b*e)) then d.discrepancy (a*b*e) else 0)) =
          ∑ r, c r * ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ e ∈ S₃,
            (γ₁ a * g r 0 a) * (γ₂ b * g r 1 b) * (γ₃ e * g r 2 e) *
              (if history (a*b*e) then d.discrepancy (a*b*e) else 0) := by
  intro d B g₀ S₁ S₂ S₃ γ₁ γ₂ γ₃ history
  have hu : 0 ≤ d.U := by
    change 0 ≤ ((2^s.k:ℕ):ℝ)
    positivity
  have hB (i) (p) (hp : p ∈ B i) : p.Prime ∧ w ≤ (p : ℝ) :=
    ⟨(mem_actualPrimeFineLabelFinset.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hUpper (i) (p) (hp : p ∈ B i) : p ≤ labelUpper s.N tau key i :=
    actualPrimeFineLabelFinset_le_integerUpper (mem_filter.mp hp).1
  have hGroup (J : List (Fin (word key).length)) (q : ℕ) (hq : q ∈ groupSupport B J) :
      0 < q ∧ (q : ℝ) ≤ wp (fun i => (labelUpper s.N tau key i : ℝ)) J :=
    ⟨Nat.pos_of_ne_zero (groupSupport_rough B J (fun i _ p hp => hB i p hp) hq).1,
      group_ceiling _ _ _ hUpper hq⟩
  obtain ⟨c, hc, g, hg, hEq⟩ := grouped_residual_cut_modes s.N hN ζ d hu
  refine ⟨c, hc, g, hg, hEq S₁ S₂ S₃ γ₁ γ₂ γ₃ history ?_ ?_ ?_⟩
  · intro q hq _
    have h := hGroup J₁ q hq
    exact mem_Icc.mpr ⟨h.1, by exact_mod_cast h.2.trans hE₁⟩
  · intro q hq _
    have h := hGroup J₂ q hq
    exact mem_Icc.mpr ⟨h.1, by exact_mod_cast h.2.trans hE₂⟩
  · intro q _ hq
    obtain ⟨a, e, ha, hL, he, rfl⟩ := attached_coefficient_active hq
    have h := hGroup J₃ e he
    refine mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_ne_zero
      (actualSmallRosserSupport_squarefree _ _ _ ha).ne_zero) h.1, ?_⟩
    have hle := mul_le_mul hL.le h.2 (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) a])
    exact_mod_cast hle.trans hE₃

#print axioms ImbalancedChen.P3BActualTaggedPhysicalCut.grouped_residual_cut_modes
#print axioms ImbalancedChen.P3BActualTaggedPhysicalCut.physical_residual_modes
#print axioms ImbalancedChen.P3BActualTaggedPhysicalCut.physical_residual_iff

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualTaggedPhysicalCut.grouped_residual_cut_modes,
    `ImbalancedChen.P3BActualTaggedPhysicalCut.physical_residual_modes,
    `ImbalancedChen.P3BActualTaggedPhysicalCut.physical_residual_iff]
  let accepted : Array Name := #[
    `ImbalancedChen.P4AModulusSlotFourierCut.split_cut,
    `ImbalancedChen.P4AModulusSlotFourierCut.log_period,
    `ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.numeric_downward]
  for n in accepted do
    unless (env.find? n).isSome do throwError "Missing frontier {n}"
  let projectName := fun n : Name =>
    match env.getModuleIdxFor? n with
    | some idx => (`ImbalancedChen).isPrefixOf env.header.moduleNames[idx]!
    | none => false
  let namesJson := fun ns : Array Name => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing dependency {n}"
    let typeConstants := ci.type.getUsedConstants
    let proofValueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson proofValueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ proofValueConstants do
      if projectName d && !seen.contains d && !accepted.contains n then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("accepted_frontier", namesJson accepted), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f043_tagged_physical_cut_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_TAGGED_PHYSICAL_CUT_GRAPH_WRITTEN nodes={nodes.size}"

