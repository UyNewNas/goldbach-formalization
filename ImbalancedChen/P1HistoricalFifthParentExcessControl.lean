import ImbalancedChen.P1HistoricalFifthCommonExponentAdmission
import ImbalancedChen.P5OriginalCommonRefinedPreservation

/-!
P1.4 -> P1.5 quantitative control of exactly the old/new parent change.

The original typed row/owner bank and fourth-source inputs are unchanged.
The old and the common fifth finite maxima have identical row eligibility
and pointwise candidate functions; only their inherited fourth seed differs.
No coefficientwise signed gain or independent reserve is inferred here.
-/
namespace ImbalancedChen.P1HistoricalFifthParentExcessControl
noncomputable section
open scoped Classical
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P1HistoricalFifthCommonExponentAdmission
open ImbalancedChen.P1HistoricalFifthGlobalOwnerGate
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalVariableFourthContinuation
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover
open ImbalancedChen.P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

def parentExcess (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ) (pre : List ℕ) : ℝ :=
  ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent4
    (sourceData rows4 licensed4 e q chi omega) N (rosserAncestor 4 pre) -
      inherited4 e chi (refinedMesh q) omega N rows4 licensed4 pre

/-- The actual common fourth seed dominates the original fourth seed. -/
theorem parentExcess_nonneg
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ) (pre : List ℕ) :
    0 ≤ parentExcess rows4 licensed4 e q chi omega N pre := by
  apply sub_nonneg.mpr
  have h := ImbalancedChen.P5OriginalCommonRefinedPreservation.original_exponent4_le_common
    (sourceData rows4 licensed4 e q chi omega) N (rosserAncestor 4 pre)
  simpa only [inherited4, sourceData] using h

/-- For depth-five prefixes, changed-parent is exactly strict positive
fourth-cap excess, not an uncalibrated Boolean flag. -/
theorem changedParent_iff_positive_excess
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ)
    (pre : List ℕ) (hlen : pre.length = 5) :
    pre ∈ changedParentPrefixes rows4 licensed4 e q chi omega N ↔
      0 < parentExcess rows4 licensed4 e q chi omega N pre := by
  have hn := parentExcess_nonneg rows4 licensed4 e q chi omega N pre
  constructor
  · rintro ⟨_, hne⟩
    have hx : parentExcess rows4 licensed4 e q chi omega N pre ≠ 0 := by
      intro h
      exact hne (sub_eq_zero.mp h)
    exact lt_of_le_of_ne hn (Ne.symm hx)
  · intro hp
    refine ⟨hlen, ?_⟩
    intro heq
    have hz : parentExcess rows4 licensed4 e q chi omega N pre = 0 :=
      sub_eq_zero.mpr heq
    linarith

/-- Reuse the already compiled actual common preservation theorem; no
new mathematical assumption about the parent/owner data. -/
theorem common_fifth_excess_nonneg
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ) (pre : List ℕ) :
    0 ≤
      ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5
        (sourceData rows4 licensed4 e q chi omega) N pre -
      ImbalancedChen.P1OriginalVariableFifthContinuation.exponent5
        e chi (refinedMesh q) omega N rows4 licensed4
        (globalOwners e q chi omega) (licensedRows e q chi omega) pre := by
  apply sub_nonneg.mpr
  have h := ImbalancedChen.P5OriginalCommonRefinedPreservation.original_exponent5_le_common
    (sourceData rows4 licensed4 e q chi omega) N pre
  simpa only [sourceData] using h

/-- Finite maxima of the SAME candidate bank are 1-Lipschitz with
respect to increasing the inherited seed. -/
private theorem finiteMax_seed_change_upper {ι : Type*} (rows : Finset ι)
    (eligible : ι → Prop) (profile : ι → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    finiteMax rows eligible profile b - finiteMax rows eligible profile a ≤ b - a := by
  have hb : finiteMax rows eligible profile b ≤
      finiteMax rows eligible profile a + (b - a) := by
    apply finiteMax_le
    · have ha := finiteMax_seed_le rows eligible profile a
      linarith
    · intro r hr he
      have hrle := finiteMax_row_le rows eligible profile a r hr he
      linarith
  linarith

/-- The full fifth-cap change is bounded by the REAL old-to-common
fourth-ancestor excess, at every prefix (including all changed parents).
No numerical or signed-density conclusion is hidden in this bound. -/
theorem common_fifth_excess_le_parentExcess
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ) (pre : List ℕ) :
    ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5
        (sourceData rows4 licensed4 e q chi omega) N pre -
      ImbalancedChen.P1OriginalVariableFifthContinuation.exponent5
        e chi (refinedMesh q) omega N rows4 licensed4
        (globalOwners e q chi omega) (licensedRows e q chi omega) pre
      ≤ parentExcess rows4 licensed4 e q chi omega N pre := by
  have hab := (sub_nonneg.mp
    (parentExcess_nonneg rows4 licensed4 e q chi omega N pre))
  by_cases hlen : pre.length = 5
  · have h := finiteMax_seed_change_upper
      (licensedRows e q chi omega)
      (fun r => eligible e chi (refinedMesh q) omega
        (globalOwners e q chi omega) r (primeHistoryLogCoordinates N 5 pre))
      (fun r => candidate (e : ℝ) r.selected
        (primeHistoryLogCoordinates N 5 pre)) hab
    simpa only [parentExcess,
      ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5,
      ImbalancedChen.P1OriginalVariableFifthContinuation.exponent5,
      ImbalancedChen.P1OriginalVariableFifthContinuation.inherited4,
      sourceData, if_pos hlen] using h
  · simp only [parentExcess,
      ImbalancedChen.P5OriginalCommonRefinedConstructor.exponent5,
      ImbalancedChen.P1OriginalVariableFifthContinuation.exponent5,
      ImbalancedChen.P1OriginalVariableFifthContinuation.inherited4,
      sourceData, if_neg hlen, le_refl]

end
end ImbalancedChen.P1HistoricalFifthParentExcessControl
