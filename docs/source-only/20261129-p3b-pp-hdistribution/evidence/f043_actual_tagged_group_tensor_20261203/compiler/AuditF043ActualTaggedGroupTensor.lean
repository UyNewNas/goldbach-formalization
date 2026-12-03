import ImbalancedChen.P3BActualTaggedGroupTensor
import Lean

open ImbalancedChen ImbalancedChen.Part3 Finset
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P5Z.HBRightClosedDyadicRoles
open ImbalancedChen.P3BActualTaggedRankTwo ImbalancedChen.P3BActualTaggedUnitSlots
open ImbalancedChen.P3BActualTaggedHighRank ImbalancedChen.P3BActualTaggedGroupTensor
open ImbalancedChen.P5Z.ActualCompactWeightedSlots ImbalancedChen.Part3.MarkedWholeBoxTensor
open scoped Classical BigOperators

example (N cap : ℕ) (w tau L : ℝ) (key : Key) (J : List (Fin (word key).length)) (q : ℕ) :
    let B := indexedBins N tau w key
    let g : Fin (word key).length → ℕ → ℂ := fun _ _ => 1
    ‖coefficient B g J q‖ ≤ 1 ∧
      ‖attachedCoefficient B g J N cap w L (word key).length q‖ ≤ 1 := by
  intro B g
  have hB (i) (_ : i ∈ J) (p) (hp : p ∈ B i) : p.Prime ∧ w ≤ (p : ℝ) :=
    ⟨(mem_actualPrimeFineLabelFinset.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hg (i) (p) : ‖g i p‖ = 1 := norm_one
  exact ⟨norm_coefficient_le_one B g J q (fun i hi p hp => (hB i hi p hp).1) hg,
    norm_attached_coefficient_le_one B g J N cap w L (word key).length q hB hg⟩

example {K cap : ℕ} {b trim width ζ w tau ell : ℝ} (s : Row K b trim width ζ)
    (hN : 2 ≤ s.N) (ht : 0 < tau) (hell : ell ≤ 1/1000)
    (owner : Block) (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (J₁ J₂ J₃ : (key : Key) → List (Fin (word key).length))
    (hpart : ∀ key ∈ highCells keep tag s.N cap w ((s.N:ℝ)^(19/96:ℝ)) tau,
      (List.finRange (word key).length).Perm (J₁ key ++ J₂ key ++ J₃ key)) :
    let z := (s.N:ℝ)^(19/96:ℝ)
    let L := (s.N:ℝ)^ell
    let Q := P4AUpperTaggedBetaAttachment.support s.N cap w z
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag s.N cap w z tau L
    let d := s.ownerAtom owner
    (∑ q ∈ Q \ paidModuli s.N cap w z with ∀ j, ¬ unitSlotLegal s.N ζ d j q,
      (ρ q : ℂ) * d.discrepancy q) =
      ∑ key ∈ highCells keep tag s.N cap w z tau,
        let B := indexedBins s.N tau w key
        let g : Fin (word key).length → ℕ → ℂ := fun _ _ => 1
        let C : ℂ := (actualPrimeFineWordMultiplicity (word key) : ℂ)⁻¹ *
          (J₁ key).length.factorial * (J₂ key).length.factorial * (J₃ key).length.factorial
        C * ∑ q₁ ∈ groupSupport B (J₁ key), ∑ q₂ ∈ groupSupport B (J₂ key),
          ∑ q₃ ∈ attachedGroupSupport B (J₃ key) s.N cap w,
            coefficient B g (J₁ key) q₁ * coefficient B g (J₂ key) q₂ *
              attachedCoefficient B g (J₃ key) s.N cap w L (word key).length q₃ *
                (if tagAtPhysical s.N cap w z tag key.1 (q₁*q₂*q₃) ∧
                  (s.N:ℝ)^(21/100:ℝ) < (↑(q₁*q₂*q₃):ℝ) then
                  (if ∀ j, ¬ unitSlotLegal s.N ζ d j (q₁*q₂*q₃) then
                    d.discrepancy (q₁*q₂*q₃) else 0)
                else 0) := by
  intro z L Q ρ d
  rw [sum_filter]
  simpa only [mul_ite, mul_zero] using
    (sum_nonpaid_tagged_eq_grouped hN ht hell keep tag J₁ J₂ J₃ hpart
      (fun q => if ∀ j, ¬ unitSlotLegal s.N ζ d j q then d.discrepancy q else 0))

#print axioms ImbalancedChen.P3BActualTaggedGroupTensor.sum_nonpaid_tagged_eq_grouped
#print axioms ImbalancedChen.P3BActualTaggedGroupTensor.tagged_cell_three_groups
#print axioms ImbalancedChen.P3BActualTaggedGroupTensor.tagged_cell_normalized

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualTaggedGroupTensor.sum_nonpaid_tagged_eq_grouped,
    `ImbalancedChen.P3BActualTaggedGroupTensor.tagged_cell_three_groups,
    `ImbalancedChen.P3BActualTaggedGroupTensor.tagged_cell_normalized]
  let accepted : Array Name := #[
    `ImbalancedChen.P3BActualTaggedHighRank.sum_nonpaid_tagged_eq_cells,
    `ImbalancedChen.P3BActualTaggedHighRank.high_cell_upper_endpoint,
    `ImbalancedChen.actualPrimeFineWord_literal_multiplicity,
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.three_group_mode,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.universe_coprime_target]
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
  liftIO <| IO.FS.writeFile "f043_tagged_group_tensor_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_TAGGED_GROUP_TENSOR_GRAPH_WRITTEN nodes={nodes.size}"

