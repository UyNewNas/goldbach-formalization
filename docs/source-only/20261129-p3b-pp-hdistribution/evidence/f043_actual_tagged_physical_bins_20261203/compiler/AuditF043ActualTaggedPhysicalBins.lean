import ImbalancedChen.P3BActualTaggedRegularSum
import Lean

open ImbalancedChen ImbalancedChen.Part3 Finset
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P5Z.HBRightClosedDyadicRoles
open ImbalancedChen.P3BActualSmoothFourierInsertion ImbalancedChen.P3BActualSmoothCarrierWidening
open ImbalancedChen.P3BActualTaggedRankTwo ImbalancedChen.P3BActualTaggedUnitSlots
open ImbalancedChen.P3BActualTaggedHighRank ImbalancedChen.P3BActualTaggedGroupTensor
open ImbalancedChen.P3BActualTaggedRegularMedium ImbalancedChen.P3BActualTaggedRegularSum
open ImbalancedChen.P5Z.ActualCompactWeightedSlots
open scoped BigOperators Classical

example {K cap : ℕ} {b trim width ζ w ell tau : ℝ} (s : Row K b trim width ζ)
    (hN : 2 ≤ s.N) (hwidth : 0 < width) (hU : (1:ℝ) < ((2^s.k:ℕ):ℝ))
    (hell : ell ≤ 1/1000)
    (hCaps : ∀ p₀ p₁ : List ℕ, List.Forall₂ Owns s.pair.1 p₀ →
      List.Forall₂ Owns s.pair.2 p₁ → p₀.prod ≤ s.N ∧ p₁.prod ≤ s.N)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    let N := s.N
    let z := (N:ℝ)^(19/96:ℝ)
    let L := (N:ℝ)^ell
    let Q := P4AUpperTaggedBetaAttachment.support N cap w z \ paidModuli N cap w z
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    finiteProductSignedError (widenedCarrier width N) Q N (fun q => (ρ q : ℂ))
      (modeBlockMass K N s.j s.order s.pair s.xi) =
    s.modeScalar * ∑ owner ∈ s.ownerBank,
      let d := s.ownerAtom owner
      let B := physicalEligibleCells N cap w z tau L ζ d keep tag
      (∑ q ∈ unitSlotModuli N cap w z ζ d, (ρ q : ℂ) * d.discrepancy q) +
        (∑ key ∈ B, regularCellError N cap w z tau L ζ tag key d) +
        (∑ key ∈ highCells keep tag N cap w z tau \ B,
          regularCellError N cap w z tau L ζ tag key d) := by
  intro N z L Q ρ
  rw [s.mode_error_eq_sum_medium_discrepancies hN hwidth hU hCaps]
  congr 1
  apply sum_congr rfl
  intro owner _
  let d := s.ownerAtom owner
  let E := physicalEligibleCells N cap w z tau L ζ d keep tag
  let S := highCells keep tag N cap w z tau
  let F (q : ℕ) := (ρ q : ℂ) * d.discrepancy q
  have hcut : (∑ q ∈ Q, F q) = (∑ q ∈ unitSlotModuli N cap w z ζ d, F q) +
      ∑ q ∈ Q with ∀ j, ¬unitSlotLegal N ζ d j q, F q := by
    simpa only [unitSlotModuli, Q, not_exists] using
      (sum_filter_add_sum_filter_not Q (fun q => ∃ j, unitSlotLegal N ζ d j q) F).symm
  have hCells :
      (∑ q ∈ Q with ∀ j, ¬unitSlotLegal N ζ d j q, F q) =
      ∑ key ∈ S, regularCellError N cap w z tau L ζ tag key d := by
    rw [sum_filter]
    simpa only [F, regularCellError, signedSmall, word, List.length_map, mul_ite, mul_zero, ite_and]
      using sum_nonpaid_tagged_eq_cells hN hell keep tag
        (fun q => if ∀ j, ¬unitSlotLegal N ζ d j q then d.discrepancy q else 0)
  have hsplit := sum_sdiff (f := fun key => regularCellError N cap w z tau L ζ tag key d)
    (show E ⊆ S from filter_subset _ _)
  change (∑ q ∈ Q, F q) = (∑ q ∈ unitSlotModuli N cap w z ζ d, F q) +
    (∑ key ∈ E, regularCellError N cap w z tau L ζ tag key d) +
    (∑ key ∈ S \ E, regularCellError N cap w z tau L ζ tag key d)
  rw [hcut, hCells, ← hsplit]
  let U := ∑ q ∈ unitSlotModuli N cap w z ζ d, F q
  let B := ∑ key ∈ E, regularCellError N cap w z tau L ζ tag key d
  let R := ∑ key ∈ S \ E, regularCellError N cap w z tau L ζ tag key d
  change U + (R+B) = U+B+R
  exact (congrArg (U + ·) (add_comm R B)).trans (add_assoc U B R).symm

example (N cap : ℕ) (w z tau L ζ : ℝ) (d : MediumAtom)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    eligibleCells N cap w z tau L ζ d keep tag ⊆
      physicalEligibleCells N cap w z tau L ζ d keep tag := by
  intro key hkey
  obtain ⟨hactive, hreg, hpart⟩ := mem_filter.mp hkey
  exact mem_filter.mpr ⟨hactive, regularBox_physical hreg, hpart⟩

#print axioms ImbalancedChen.P3BActualTaggedRegularSum.eventually_physical_eligible_cells_occupied_medium_modes

#print axioms ImbalancedChen.P3BActualTaggedRegularMedium.eventually_tagged_physical_cell_owner_saving
#print axioms ImbalancedChen.P3BActualTaggedGroupTensor.tagged_cell_physical_groups

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualTaggedRegularSum.eventually_physical_eligible_cells_occupied_medium_modes,
    `ImbalancedChen.P3BActualTaggedRegularMedium.eventually_tagged_physical_cell_owner_saving,
    `ImbalancedChen.P3BActualTaggedGroupTensor.tagged_cell_physical_groups]
  let accepted : Array Name := #[
    `ImbalancedChen.P3BActualTaggedPhysicalCut.grouped_residual_cut_modes,
    `ImbalancedChen.P5Z.ActualCompactWordMediumReturn.eventually_actual_squarefree_tensor_saving,
    `ImbalancedChen.P3BActualTaggedHighRank.high_cell_upper_endpoint,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.modeScalar_norm_le_log_sq,
    `ImbalancedChen.actualPrimeSlotBox_prod_le_upper]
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
  liftIO <| IO.FS.writeFile "f043_tagged_physical_bins_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_TAGGED_PHYSICAL_BINS_GRAPH_WRITTEN nodes={nodes.size}"

