import ImbalancedChen.P5OriginalCommonRefinedConstructor
/-! Exact previously accepted generic cap identities, extracted in the
backup context. The actual archive-dependent declarations are not built
in this minimal dependency replay. -/
namespace ImbalancedChen.P1HistoricalFifthChangedParentFallbackReduction
noncomputable section
open scoped Classical BigOperators
open P1OriginalVariableFourthContinuation
open P2OriginalFourthCapProducerInterface
open P5OriginalCommonRefinedConstructor (OriginalData)
private theorem finiteMax_max_seed {ι : Type*} (rows : Finset ι)
    (ok : ι → Prop) (f : ι → ℝ) (a b : ℝ) :
    finiteMax rows ok f (max a b) = max (finiteMax rows ok f a) b := by
  apply le_antisymm
  · apply finiteMax_le
    · exact max_le ((finiteMax_seed_le rows ok f a).trans (le_max_left _ _))
        (le_max_right _ _)
    · intro r hr he
      exact (finiteMax_row_le rows ok f a r hr he).trans (le_max_left _ _)
  · apply max_le
    · apply finiteMax_le
      · exact (le_max_left a b).trans (finiteMax_seed_le rows ok f (max a b))
      · intro r hr he
        exact finiteMax_row_le rows ok f (max a b) r hr he
    · exact (le_max_right a b).trans (finiteMax_seed_le rows ok f (max a b))

abbrev oldFour (d : OriginalData) (N : ℝ) (pre : List ℕ) :=
  P1OriginalVariableFourthContinuation.exponent4 (d.e : ℝ) d.chi d.m d.omega N
    d.rows4 (producerEligible d.licensed4) (fun r => r.bufferedCandidate (d.e : ℝ)) pre

abbrev oldFive (d : OriginalData) (N : ℝ) (pre : List ℕ) :=
  P1OriginalVariableFifthContinuation.exponent5 d.e d.chi d.m d.omega N
    d.rows4 d.licensed4 d.J5 d.rows5 pre

abbrev fallbackFour (d : OriginalData) (N : ℝ) (pre : List ℕ) :=
  P5OriginalCommonRefinedConstructor.fallbackSeed d N (rosserAncestor 4 pre)

/-- Exact fourth-level cancellation; no row needs to be enumerated again. -/
theorem common_four_eq_max_fallback (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    P5OriginalCommonRefinedConstructor.exponent4 d N pre =
      max (oldFour d N pre) (P5OriginalCommonRefinedConstructor.fallbackSeed d N pre) := by
  unfold oldFour P5OriginalCommonRefinedConstructor.exponent4
    P1OriginalVariableFourthContinuation.exponent4
    P5OriginalCommonRefinedConstructor.lambda3 P5OriginalCommonRefinedConstructor.originalSeed
  split_ifs
  · exact finiteMax_max_seed _ _ _ _ _
  · rfl

/-- Both row banks are literally unchanged. The only additional candidate
in the final fifth maximum is the ideal fallback on its actual ancestor. -/
theorem common_five_eq_max_fallback (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    P5OriginalCommonRefinedConstructor.exponent5 d N pre =
      max (oldFive d N pre) (fallbackFour d N pre) := by
  unfold oldFive P5OriginalCommonRefinedConstructor.exponent5
    P1OriginalVariableFifthContinuation.exponent5
    P1OriginalVariableFifthContinuation.inherited4 fallbackFour
  rw [common_four_eq_max_fallback]
  split_ifs
  · exact finiteMax_max_seed _ _ _ _ _
  · rfl

/-- The actual old fifth cap already contains the old third seed. -/
theorem original_seed_le_old_five (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    P5OriginalCommonRefinedConstructor.originalSeed d N (rosserAncestor 4 pre) ≤
      oldFive d N pre := by
  have hseed : P5OriginalCommonRefinedConstructor.originalSeed d N (rosserAncestor 4 pre) ≤
      oldFour d N (rosserAncestor 4 pre) := by
    exact seedExponent_le_exponent4 _ _ _ _ _ _ _ _ _
  have hfour : oldFour d N (rosserAncestor 4 pre) ≤ oldFive d N pre := by
    unfold oldFive P1OriginalVariableFifthContinuation.exponent5
      P1OriginalVariableFifthContinuation.inherited4
    split_ifs
    · exact finiteMax_seed_le _ _ _ _
    · exact le_rfl
  exact hseed.trans hfour

/-- A real increase can only be an active corrected second or third
fallback. An attained common fourth/fifth row is not an independent source
of the changed-parent increase. -/
theorem strict_fifth_change_iff_fallback (d : OriginalData) (N : ℝ) (pre : List ℕ) :
    oldFive d N pre < P5OriginalCommonRefinedConstructor.exponent5 d N pre ↔
      oldFive d N pre < fallbackFour d N pre := by
  rw [common_five_eq_max_fallback]
  constructor
  · intro h
    by_contra hn
    rw [max_eq_left (le_of_not_gt hn)] at h
    exact (lt_irrefl _) h
  · exact fun h => h.trans_le (le_max_right _ _)


end
end ImbalancedChen.P1HistoricalFifthChangedParentFallbackReduction
