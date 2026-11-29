import ImbalancedChen.P1HistoricalFifthParentExcessControl

/-!
Finite signed-weight accounting for the actual common fifth-cap shift.
This is a bound for the CAP shift itself, NOT an unproved bound for a
signed PP density integral. Subsequent analytic transfer must certify
its own weight/sensitivity and the historical finite-prefix support.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentSignedCapBound
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P1HistoricalFifthCommonExponentAdmission
open ImbalancedChen.P1HistoricalFifthParentExcessControl
open ImbalancedChen.P1HistoricalFifthGlobalOwnerGate
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover
open ImbalancedChen.P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- A finite signed combination of actual fifth-cap changes is supported
ONLY where the fourth ancestor changes, and is controlled by the exact
nonnegative fourth-parent excess. The weights may have either sign. -/
theorem signed_fifth_cap_shift_le_changed_parent_excess
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ)
    (F : Finset (List ℕ)) (w : List ℕ → ℝ)
    (hlen : ∀ pre ∈ F, pre.length = 5) :
    |∑ pre ∈ F, w pre *
      (ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5
        (sourceData rows4 licensed4 e q chi omega) N pre -
      ImbalancedChen.P1OriginalVariableFifthContinuation.exponent5
        e chi (refinedMesh q) omega N rows4 licensed4
        (globalOwners e q chi omega) (licensedRows e q chi omega) pre)| ≤
      ∑ pre ∈ F.filter
          (fun pre => pre ∈ changedParentPrefixes rows4 licensed4 e q chi omega N),
        |w pre| * parentExcess rows4 licensed4 e q chi omega N pre := by
  let delta : List ℕ → ℝ := fun pre =>
    ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5
      (sourceData rows4 licensed4 e q chi omega) N pre -
    ImbalancedChen.P1OriginalVariableFifthContinuation.exponent5
      e chi (refinedMesh q) omega N rows4 licensed4
      (globalOwners e q chi omega) (licensedRows e q chi omega) pre
  change |∑ pre ∈ F, w pre * delta pre| ≤
    ∑ pre ∈ F.filter (fun pre =>
      pre ∈ changedParentPrefixes rows4 licensed4 e q chi omega N),
      |w pre| * parentExcess rows4 licensed4 e q chi omega N pre
  have hdelta0 (pre : List ℕ) : 0 ≤ delta pre :=
    common_fifth_excess_nonneg rows4 licensed4 e q chi omega N pre
  have hdelta4 (pre : List ℕ) :
      delta pre ≤ parentExcess rows4 licensed4 e q chi omega N pre :=
    common_fifth_excess_le_parentExcess rows4 licensed4 e q chi omega N pre
  have hzero (pre : List ℕ) (hp : pre ∈ F)
      (hnot : pre ∉ changedParentPrefixes rows4 licensed4 e q chi omega N) :
      delta pre = 0 := by
    have hn : ¬0 < parentExcess rows4 licensed4 e q chi omega N pre := by
      intro hpos
      exact hnot ((changedParent_iff_positive_excess
        rows4 licensed4 e q chi omega N pre (hlen pre hp)).mpr hpos)
    have hparent : parentExcess rows4 licensed4 e q chi omega N pre = 0 :=
      le_antisymm (le_of_not_gt hn)
        (parentExcess_nonneg rows4 licensed4 e q chi omega N pre)
    apply le_antisymm
    · simpa only [hparent] using hdelta4 pre
    · exact hdelta0 pre
  have hs : (∑ pre ∈ F, |w pre| * delta pre) =
      ∑ pre ∈ F.filter (fun pre =>
        pre ∈ changedParentPrefixes rows4 licensed4 e q chi omega N),
        |w pre| * delta pre := by
    symm
    apply Finset.sum_subset
    · intro pre hp
      exact (Finset.mem_filter.mp hp).1
    · intro pre hp hnot
      have hn : pre ∉ changedParentPrefixes rows4 licensed4 e q chi omega N := by
        intro hc
        exact hnot (Finset.mem_filter.mpr ⟨hp, hc⟩)
      rw [hzero pre hp hn, mul_zero]
  calc
    |∑ pre ∈ F, w pre * delta pre| ≤
        ∑ pre ∈ F, |w pre * delta pre| :=
      Finset.abs_sum_le_sum_abs (fun pre => w pre * delta pre) F
    _ = ∑ pre ∈ F, |w pre| * delta pre := by
      apply Finset.sum_congr rfl
      intro pre hp
      rw [abs_mul, abs_of_nonneg (hdelta0 pre)]
    _ = ∑ pre ∈ F.filter (fun pre =>
        pre ∈ changedParentPrefixes rows4 licensed4 e q chi omega N),
        |w pre| * delta pre := hs
    _ ≤ ∑ pre ∈ F.filter (fun pre =>
        pre ∈ changedParentPrefixes rows4 licensed4 e q chi omega N),
        |w pre| * parentExcess rows4 licensed4 e q chi omega N pre := by
      apply Finset.sum_le_sum
      intro pre hp
      exact mul_le_mul_of_nonneg_left (hdelta4 pre) (abs_nonneg _)

end
end ImbalancedChen.P1HistoricalFifthChangedParentSignedCapBound
