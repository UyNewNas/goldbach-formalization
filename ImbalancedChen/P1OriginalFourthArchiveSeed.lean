import ImbalancedChen.P1OriginalFourthArchiveIntegral

/-!
Lowering a legal inherited historical seed can only increase the physical
difference of the actual archived profile. The row candidates, their buffer
and the verified original admission predicate remain fixed.
-/
namespace ImbalancedChen.P1OriginalFourthArchiveSeed

noncomputable section
open Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalVariableFourthContinuation (producerEligible producerProfile4 profile4
  finiteMax_seed_le finiteMax_row_le finiteMax_le producerProfile4_seed_le)
open OriginalU2CoupledRecurrenceSourceOnly (upper upper_antitone_gt_one)

theorem archiveProfile_seed_max (e a b : ℝ) (hab : a ≤ b) (t : Point) :
    producerProfile4 e originalRows4 originalAdmission4 b t =
      max b (producerProfile4 e originalRows4 originalAdmission4 a t) := by
  let E : ProducerRow → Prop := fun row => producerEligible originalAdmission4 row t
  let V : ProducerRow → ℝ := fun row => row.bufferedCandidate e t
  unfold producerProfile4 profile4
  change P1OriginalVariableFourthContinuation.finiteMax originalRows4 E V b =
    max b (P1OriginalVariableFourthContinuation.finiteMax originalRows4 E V a)
  apply le_antisymm
  · apply finiteMax_le
    · exact le_max_left _ _
    · intro row hm he
      exact (finiteMax_row_le originalRows4 E V a row hm he).trans (le_max_right _ _)
  · apply max_le
    · exact finiteMax_seed_le originalRows4 E V b
    · apply finiteMax_le
      · exact hab.trans (finiteMax_seed_le originalRows4 E V b)
      · intro row hm he
        exact finiteMax_row_le originalRows4 E V b row hm he

/-- The actual physical archive difference at any inherited seed. -/
def archiveSeedDensity (e seed : ℝ) (t : Point) : ℝ :=
  4 * (upper ((seed - total t) / t 3) -
    upper ((producerProfile4 e originalRows4 originalAdmission4 seed t - total t) / t 3)) /
      (t 0 * t 1 * t 2 * (t 3)^2)

theorem archiveSeedDensity_oldCap_zero (t : Point) :
    archiveSeedDensity 0 (oldCap t) t = P1OriginalFourthPrefixPhysicalGain.archiveDensity t := rfl

theorem archiveSeedDensity_antitone_legal (e a b : ℝ) (hab : a ≤ b) (t : Point)
    (ht : ∀ i, 0 < t i) (ha : 1 < (a - total t) / t 3) :
    archiveSeedDensity e b t ≤ archiveSeedDensity e a t := by
  have h3 := ht 3
  have hden : 0 ≤ t 0 * t 1 * t 2 * (t 3)^2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (ht 0).le (ht 1).le) (ht 2).le)
      (sq_nonneg _)
  let L := producerProfile4 e originalRows4 originalAdmission4 a t
  have hL : a ≤ L := producerProfile4_seed_le _ _ _ _ _
  have horder := div_le_div_of_nonneg_right (sub_le_sub_right hab (total t)) h3.le
  have hres := div_le_div_of_nonneg_right (sub_le_sub_right hL (total t)) h3.le
  have hu := upper_antitone_gt_one ha (ha.trans_le horder) horder
  have hLupper := upper_antitone_gt_one ha (ha.trans_le hres) hres
  unfold archiveSeedDensity
  rw [archiveProfile_seed_max e a b hab t]
  change (4 * (upper ((b - total t) / t 3) - upper ((max b L - total t) / t 3))) /
      (t 0 * t 1 * t 2 * (t 3)^2) ≤
    (4 * (upper ((a - total t) / t 3) - upper ((L - total t) / t 3))) /
      (t 0 * t 1 * t 2 * (t 3)^2)
  by_cases hb : b ≤ L
  · rw [max_eq_right hb]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hu _) (by norm_num)) hden
  · rw [max_eq_left (le_of_not_ge hb), sub_self, mul_zero, zero_div]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hLupper)) hden

end
end ImbalancedChen.P1OriginalFourthArchiveSeed
