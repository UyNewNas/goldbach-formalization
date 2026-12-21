import ImbalancedChen.P4AOriginalNewFifthUnionCore
import ImbalancedChen.P5OriginalCommonFourthActualAdmission
import ImbalancedChen.P5OriginalFifthArchiveFiniteIdentity

/-! Frozen rank-five finite caller. The proof-only hFirst projection is
supplied by original Python geometry, not by rebuilding the 94 row checks. -/
namespace ImbalancedChen.P5OriginalCommonFifthPhysicalCaller
noncomputable section
open scoped Classical BigOperators
open P5OriginalCommonRefinedConstructor P5OriginalCommonRefinedPreservation
open P5OriginalCommonFourthActualAdmission
open P1CorrectedFifthCausalTupleDictionary
open P4AOriginalVariableFifthPhysicalLedger

def actualCharge (d : OriginalData) (N cap : ℕ) (z : ℝ) : ℝ :=
  ((firstExitDepthFrontier 4 (common3 d (N : ℝ))
    (fun p : ℕ => 1 / ((p : ℝ) - 1)) [] true 1 (roughPrimeUniverse N cap 0 z)).map
    (fun frontier => ((firstExitNextSelectionCandidates (fun p : ℕ => 1 / ((p : ℝ) - 1))
      frontier.selectedPrefix frontier.positive frontier.mass frontier.remaining).map
      (fun candidate => (candidate.selectedPrefix.map (fun p : ℕ => 1 / ((p : ℝ) - 1))).prod *
        (actualOwnCubeGatedMinusDensity N cap (level5 d (N : ℝ)) candidate.selectedPrefix -
          actualOwnCubeGatedMinusDensity N cap
            (fun pre => level4 d (N : ℝ) (rosserAncestor 4 pre)) candidate.selectedPrefix))).sum)).sum

def literalCharge (d : OriginalData) (N cap : ℕ) (z : ℝ) : ℝ :=
  ∑ p ∈ firstExitFrontierTuples 4 (common3 d (N : ℝ)) (roughPrimeUniverse N cap 0 z),
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      literalTupleDifference (level4 d (N : ℝ)) (level5 d (N : ℝ)) N cap p

theorem actual_h45 (d : OriginalData) (N cap : ℕ) (hN : 1 ≤ (N : ℝ)) (z : ℝ)
    (frontier candidate : FirstExitDepthState ℕ)
    (hf : frontier ∈ firstExitDepthFrontier 4 (common3 d (N : ℝ))
      (fun p : ℕ => 1 / ((p : ℝ) - 1)) [] true 1 (roughPrimeUniverse N cap 0 z))
    (hc : candidate ∈ firstExitNextSelectionCandidates
      (fun p : ℕ => 1 / ((p : ℝ) - 1)) frontier.selectedPrefix
      frontier.positive frontier.mass frontier.remaining) :
    level4 d (N : ℝ) frontier.selectedPrefix ≤ level5 d (N : ℝ) candidate.selectedPrefix := by
  have hl := firstExitDepthFrontier_selected_length 4 _ _ [] _ true 1 (by simp) frontier hf
  obtain ⟨before, q, after, _hrem, hstate⟩ :=
    (mem_firstExitNextSelectionCandidates_iff (fun p : ℕ => 1 / ((p : ℝ) - 1))
      frontier.selectedPrefix frontier.remaining frontier.positive frontier.mass candidate).mp hc
  have ha : rosserAncestor 4 candidate.selectedPrefix = frontier.selectedPrefix := by
    rw [hstate]
    calc
      rosserAncestor 4 (q :: frontier.selectedPrefix) = rosserAncestor 4 frontier.selectedPrefix :=
        rosserAncestor_cons 4 q frontier.selectedPrefix (by omega)
      _ = frontier.selectedPrefix := rosserAncestor_self_of_length 4 frontier.selectedPrefix hl
  have hh := Real.rpow_le_rpow_of_exponent_le hN (inherited4_le_exponent5 d (N : ℝ) candidate.selectedPrefix)
  simpa only [ha] using hh

/-- The actual inherited tests are proved, rather than assumed as hpre. -/
theorem raw_fourth_sub_fifth_eq_actualCharge (d : OriginalData) (N cap : ℕ)
    (hN : 1 ≤ (N : ℝ)) (z : ℝ) :
    raw (policy4 d (N : ℝ)) N cap 0 z - raw (policy5 d (N : ℝ)) N cap 0 z =
      actualCharge d N cap z := by
  have h4 := UpperPolicyFiniteBridge.firstExitRetainedPolynomial_eq_fixedRoughDensity_of_even_retained
    (policy4 d (N : ℝ)) (policy4_even d (N : ℝ)) N cap 0 z
  have h5 := UpperPolicyFiniteBridge.firstExitRetainedPolynomial_eq_fixedRoughDensity_of_even_retained
    (policy5 d (N : ℝ)) (policy5_even d (N : ℝ)) N cap 0 z
  change _ = raw (policy4 d (N : ℝ)) N cap 0 z at h4
  change _ = raw (policy5 d (N : ℝ)) N cap 0 z at h5
  rw [← h4, ← h5]
  exact actual_frozen_upper_five_ownCube_saving (common3 d (N : ℝ))
    (level4 d (N : ℝ)) (level5 d (N : ℝ)) N cap z
    (actual_common_fourth_frontier_admissible d N cap hN z)
    (actual_h45 d N cap hN z)

/-- Normalization and prime-tuple reindex preserve the complete fifth
candidate history, before either of its own admission tests. -/
theorem normalized_actualCharge_eq_literalCharge (d : OriginalData) (N cap : ℕ) (z : ℝ) :
    actualCharge d N cap z * Real.log (N : ℝ) / singularSeries N = literalCharge d N cap z := by
  let parent := common3 d (N : ℝ)
  let h := fun p : ℕ => 1 / ((p : ℝ) - 1)
  let states := firstExitDepthFrontier 4 parent h [] true 1 (roughPrimeUniverse N cap 0 z)
  let candidates (s : FirstExitDepthState ℕ) :=
    firstExitNextSelectionCandidates h s.selectedPrefix s.positive s.mass s.remaining
  let residual (pre : List ℕ) :=
    actualOwnCubeGatedMinusDensity N cap (level5 d (N : ℝ)) pre -
      actualOwnCubeGatedMinusDensity N cap (fun q => level4 d (N : ℝ) (rosserAncestor 4 q)) pre
  let F := literalTupleDifference (level4 d (N : ℝ)) (level5 d (N : ℝ)) N cap
  have hn : actualCharge d N cap z * Real.log (N : ℝ) / singularSeries N =
      (states.map (fun s => ((candidates s).map (fun c =>
        (c.selectedPrefix.map h).prod * residual c.selectedPrefix *
          (Real.log (N : ℝ) / singularSeries N))).sum)).sum := by
    simp only [List.sum_map_mul_right]
    change _ * Real.log (N : ℝ) / singularSeries N =
      actualCharge d N cap z * (Real.log (N : ℝ) / singularSeries N)
    ring
  rw [hn]
  have heq : (states.map (fun s => ((candidates s).map (fun c =>
      (c.selectedPrefix.map h).prod * residual c.selectedPrefix *
        (Real.log (N : ℝ) / singularSeries N))).sum)).sum =
      (states.map (fun s => ((candidates s).map (fun c =>
        (c.selectedPrefix.map h).prod * F (primeHistoryTuple 5 c.selectedPrefix))).sum)).sum := by
    congr 1
    apply List.map_congr_left
    intro s hs
    congr 1
    apply List.map_congr_left
    intro c hc
    have hl := (actualPrimeNextSelection_geometry 4 parent N cap z s hs c hc).1
    dsimp [F]
    rw [literalTupleDifference_history _ _ N cap c.selectedPrefix hl]
    dsimp [residual]
    ring
  rw [heq]
  exact actualPrimeFrontier_candidates_weighted_sum_eq_tuple_sum 4 parent h N cap 0 z F

end
end ImbalancedChen.P5OriginalCommonFifthPhysicalCaller

namespace ImbalancedChen.P4AOriginalNewFifthMean
noncomputable section
open Filter Topology
open scoped Classical BigOperators
open P4AOriginalNewFifthArchiveData
open P4AOriginalNewFifthUnion
open P1OriginalPrefixRowDecodeSoundness (decodeFifthRows_source_geometry)
open P1OriginalFifthGrid400RefinedFullBoxCover (refinedMesh)
open P1OriginalVariableFifthContinuation (FifthRow eligible)
open P1OriginalVariableFourthContinuation (finiteMax_eq_seed_of_outside)
open P5OriginalCommonRefinedConstructor (OriginalData exponent5 common3 old3 policy4 policy5 level4 level5)
open P5OriginalCommonRefinedSeedHull (oldFifth commonInherited oldInherited oldFourth)
open P5OriginalFifthArchiveFallbackSeparation (inherited_eq_old_below_mu fifth_eq_old_below_mu)
open P5OriginalFifthArchiveFiniteIdentity (oldQ4 oldQ5 actual_fifth_carrier_iff_below_mu)
open P5OriginalCommonFifthPhysicalCaller (literalCharge raw_fourth_sub_fifth_eq_actualCharge
  normalized_actualCharge_eq_literalCharge)
open P1CorrectedFifthCausalTupleDictionary
open P4AOriginalVariableFifthPhysicalLedger (raw fifthTupleCharge fifthSaving_normalized_eq_tupleCharge)

theorem eligible_first_lt_mu
    (hFirst : ∀ i : Position, (rawRow i).upper 0 ≤ (39 / 200 : ℚ))
    (e : ℚ) (q : ℕ) (a : ℝ) (r : FifthRow (refinedMesh q))
    (hr : r ∈ (data e q a).rows5) (t : Fin 5 → ℝ)
    (he : eligible e ((e : ℝ)/20) (refinedMesh q) a (data e q a).J5 r t) :
    t 0 < VariableEnvelope.mu := by
  rcases Finset.mem_union.mp hr with ho | hn
  · exact P5OriginalFifthArchiveFallbackSeparation.eligible_archive_first_lt_mu
      P5OriginalFourthFifthSourceInputs.originalRows4 P5OriginalFourthFifthSourceInputs.originalAdmission4
      e q ((e : ℝ)/20) a r ho t ((old_row_eligible_iff e q a r ho t).mp he)
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hs := (decodeFifthRows_source_geometry _ _ _ (rowAt_decodes i e q a j hj) t he.2.2).2.2.2
    have hu : ((rawRow i).upper 0 : ℝ) ≤ 39/200 := by exact_mod_cast hFirst i
    exact (hs 0).2.trans (hu.trans_lt (by norm_num [VariableEnvelope.mu]))

private theorem no_fifth_above
    (hFirst : ∀ i : Position, (rawRow i).upper 0 ≤ (39 / 200 : ℚ))
    (e : ℚ) (q : ℕ) (a N : ℝ) (pre : List ℕ)
    (hl : pre.length = 5) (hx : VariableEnvelope.mu ≤ primeHistoryLogCoordinates N 5 pre 0) :
    let d := data e q a
    oldFifth d N pre = oldInherited d N pre ∧ exponent5 d N pre = commonInherited d N pre := by
  let d := data e q a
  have hn : ∀ r ∈ d.rows5, ¬eligible d.e d.chi d.m d.omega d.J5 r (primeHistoryLogCoordinates N 5 pre) :=
    fun r hr he => (not_lt_of_ge hx) (eligible_first_lt_mu hFirst e q a r hr _ he)
  constructor
  · unfold oldFifth P1OriginalVariableFifthContinuation.exponent5
    rw [if_pos hl]
    exact finiteMax_eq_seed_of_outside _ _ _ _ hn
  · unfold exponent5
    rw [if_pos hl]
    exact finiteMax_eq_seed_of_outside _ _ _ _ hn

private theorem own_congr (N cap : ℕ) (Q R : List ℕ → ℝ) (pre : List ℕ) (h : Q pre = R pre) :
    actualOwnCubeGatedMinusDensity N cap Q pre = actualOwnCubeGatedMinusDensity N cap R pre := by
  simp only [actualOwnCubeGatedMinusDensity, h]

private theorem zero_local (Q4 Q5 : List ℕ → ℝ) (N cap : ℕ) (p : Fin 5 → ℕ)
    (h : Q5 (tupleHistory p) = Q4 (rosserAncestor 4 (tupleHistory p))) :
    literalTupleDifference Q4 Q5 N cap p = 0 := by
  have hraw := own_congr N cap Q5 (fun l => Q4 (rosserAncestor 4 l)) (tupleHistory p) h
  simp only [literalTupleDifference, hraw, sub_self, zero_mul, zero_div]

theorem same_local
    (hFirst : ∀ i : Position, (rawRow i).upper 0 ≤ (39 / 200 : ℚ))
    (e : ℚ) (q : ℕ) (a : ℝ) (N cap : ℕ) (p : Fin 5 → ℕ) :
    let d := data e q a
    literalTupleDifference (level4 d (N : ℝ)) (level5 d (N : ℝ)) N cap p =
      literalTupleDifference (oldQ4 d (N : ℝ)) (oldQ5 d (N : ℝ)) N cap p := by
  let d := data e q a
  have hl : (tupleHistory p).length = 5 := by simp [tupleHistory]
  by_cases hx : primeHistoryLogCoordinates (N : ℝ) 5 (tupleHistory p) 0 < VariableEnvelope.mu
  · have h4 := inherited_eq_old_below_mu d (N : ℝ) (tupleHistory p) hl hx.le
    have h5 := fifth_eq_old_below_mu d (N : ℝ) (tupleHistory p) hl hx.le
    have a4 := own_congr N cap
      (fun pre => level4 d (N : ℝ) (rosserAncestor 4 pre))
      (fun pre => oldQ4 d (N : ℝ) (rosserAncestor 4 pre)) (tupleHistory p)
      (congrArg (fun v : ℝ => (N : ℝ)^v) h4)
    have a5 := own_congr N cap (level5 d (N : ℝ)) (oldQ5 d (N : ℝ)) (tupleHistory p)
      (congrArg (fun v : ℝ => (N : ℝ)^v) h5)
    simp only [literalTupleDifference,a4,a5]
  · have he := no_fifth_above hFirst e q a (N : ℝ) (tupleHistory p) hl (le_of_not_gt hx)
    exact (zero_local (level4 d (N : ℝ)) (level5 d (N : ℝ)) N cap p
      (congrArg (fun v : ℝ => (N : ℝ)^v) he.2)).trans
      (zero_local (oldQ4 d (N : ℝ)) (oldQ5 d (N : ℝ)) N cap p
        (congrArg (fun v : ℝ => (N : ℝ)^v) he.1)).symm

theorem true_literal_charge
    (hFirst : ∀ i : Position, (rawRow i).upper 0 ≤ (39 / 200 : ℚ))
    (e : ℚ) (q : ℕ) (a : ℝ) (N cap : ℕ) (z : ℝ) :
    let d := data e q a
    literalCharge d N cap z = fifthTupleCharge d.e d.chi d.m d.omega d.rows4 d.licensed4
      d.J5 d.rows5 N cap z := by
  let d := data e q a
  let A := firstExitFrontierTuples 4 (common3 d (N : ℝ)) (roughPrimeUniverse N cap 0 z)
  let B := firstExitFrontierTuples 4 (old3 d (N : ℝ)) (roughPrimeUniverse N cap 0 z)
  let F := fun p : Fin 5 → ℕ => (∏ i, 1 / ((p i : ℝ)-1)) *
    literalTupleDifference (oldQ4 d (N : ℝ)) (oldQ5 d (N : ℝ)) N cap p
  have hz (p : Fin 5 → ℕ) (hx : ¬Real.log (p 0 : ℝ) / Real.log (N : ℝ) < VariableEnvelope.mu) :
      F p = 0 := by
    have hl : (tupleHistory p).length = 5 := by simp [tupleHistory]
    have hpre : VariableEnvelope.mu ≤ primeHistoryLogCoordinates (N : ℝ) 5 (tupleHistory p) 0 := by
      simpa only [tupleHistory_log] using le_of_not_gt hx
    have he := (no_fifth_above hFirst e q a (N : ℝ) (tupleHistory p) hl hpre).1
    have hzero := zero_local (oldQ4 d (N : ℝ)) (oldQ5 d (N : ℝ)) N cap p
      (congrArg (fun v : ℝ => (N : ℝ)^v) he)
    simp only [F,hzero,mul_zero]
  have hA : (∑ p ∈ A, F p) = ∑ p ∈ A ∪ B, F p := by
    apply Finset.sum_subset Finset.subset_union_left
    intro p hp hn
    by_cases hx : Real.log (p 0 : ℝ) / Real.log (N : ℝ) < VariableEnvelope.mu
    · exact False.elim (hn ((actual_fifth_carrier_iff_below_mu d (N : ℝ) _ p hx.le).mpr
        ((Finset.mem_union.mp hp).resolve_left hn)))
    · exact hz p hx
  have hB : (∑ p ∈ B, F p) = ∑ p ∈ A ∪ B, F p := by
    apply Finset.sum_subset Finset.subset_union_right
    intro p hp hn
    by_cases hx : Real.log (p 0 : ℝ) / Real.log (N : ℝ) < VariableEnvelope.mu
    · exact False.elim (hn ((actual_fifth_carrier_iff_below_mu d (N : ℝ) _ p hx.le).mp
        ((Finset.mem_union.mp hp).resolve_right hn)))
    · exact hz p hx
  unfold literalCharge
  simp_rw [same_local hFirst e q a]
  exact hA.trans hB.symm

end
end ImbalancedChen.P4AOriginalNewFifthMean

#print axioms ImbalancedChen.P5OriginalCommonFifthPhysicalCaller.raw_fourth_sub_fifth_eq_actualCharge
#print axioms ImbalancedChen.P5OriginalCommonFifthPhysicalCaller.normalized_actualCharge_eq_literalCharge
#print axioms ImbalancedChen.P4AOriginalNewFifthMean.true_literal_charge
