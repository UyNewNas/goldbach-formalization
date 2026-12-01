import ImbalancedChen.P1OriginalFourthPrefixRowGain
import ImbalancedChen.P1OriginalFourthRootPartition

/-!
The rowwise fourth density is compared with the unbuffered maximum over the
actual archived policy. Pairwise disjointness identifies the integral on the
checked prefix with the sum of its physical row integrals.
-/
namespace ImbalancedChen.P1OriginalFourthPrefixPhysicalGain

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
open P1OriginalFourthPackedTable (FourthWireRow)
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow toCommonRow_producer)
open P1OriginalFourthIntegerGeometryAdmission (integerGeometryAccept)
open P1OriginalFourthPrefixRowGain
open P1OriginalFourthRowQ80Integral (density density_integrable rowUnits limitingRowIntegral)
open P1OriginalFourthN8193 (stored)
open P1OriginalFourthGuillotineBlocks (box Sep)
open P1OriginalVariableFourthContinuation (producerProfile4 producerProfile4_row_le producerEligible)
open OriginalU2CoupledRecurrenceSourceOnly (upper upper_antitone_gt_one)

private theorem packed_box_eq (r : FourthWireRow) :
    box r = P1OriginalFourthRowGap.box (toCommonRow r) := by
  rfl

/-- The unbuffered physical kernel of the actual archive maximum with the old
fourth cap inherited as its seed. -/
def archiveDensity (t : Point) : ℝ :=
  let level := producerProfile4 0 originalRows4 originalAdmission4 (oldCap t) t
  4 * (upper ((oldCap t - total t) / t 3) - upper ((level - total t) / t 3)) /
    (t 0 * t 1 * t 2 * (t 3)^2)

theorem row_density_le_archiveDensity (r : FourthWireRow)
    (hr : originalAdmission4 r.toProducerRow) {t : Point} (ht : t ∈ box r) :
    density (toCommonRow r) t ≤ archiveDensity t := by
  have hb : t ∈ r.toProducerRow.box := by
    simpa only [toCommonRow_producer] using
      P1OriginalFourthRowGap.box_subset (toCommonRow r) ((packed_box_eq r) ▸ ht)
  have hg := originalAdmission4_geometry _ hr
  have ho := r.toProducerRow.ordered hg t hb
  have h3 := ho.2.1
  have h2 := h3.trans_le ho.2.2
  have h1 := h2.trans_le ho.1.2.1
  have h0 := h1.trans_le ho.1.2.2.1
  have hdom : r.toProducerRow.candidate t ≤
      producerProfile4 0 originalRows4 originalAdmission4 (oldCap t) t := by
    have h := producerProfile4_row_le 0 originalRows4 originalAdmission4 (oldCap t)
      t r.toProducerRow (originalAdmission4_mem _ hr) (show producerEligible _ _ _ from ⟨hr, hb⟩)
    simpa only [ProducerRow.candidate_eq, mul_zero, sub_zero] using h
  have hres := r.toProducerRow.residual_range hg t hb
  have hrow : 1 < (r.toProducerRow.candidate t - total t) / t 3 :=
    hres.1.trans hres.2.1
  have horder := div_le_div_of_nonneg_right (sub_le_sub_right hdom (total t)) h3.le
  have hUpper := upper_antitone_gt_one hrow (hrow.trans_le horder) horder
  simp only [density, archiveDensity, toCommonRow_producer]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hUpper _) (by norm_num))
    (by positivity : 0 ≤ t 0 * t 1 * t 2 * (t 3)^2)

def rowIndicator (r : FourthWireRow) : Point → ℝ :=
  (box r).indicator (density (toCommonRow r))

def rowDensitySum (xs : List FourthWireRow) (t : Point) : ℝ :=
  (xs.map fun r => rowIndicator r t).sum

private theorem box_measurable (r : FourthWireRow) : MeasurableSet (box r) := by
  unfold box
  exact measurableSet_logPrimeBox _ _

private theorem rowIndicator_integrable (r : FourthWireRow)
    (hr : integerGeometryAccept (toCommonRow r) = true) :
    Integrable (rowIndicator r) := by
  apply IntegrableOn.integrable_indicator _ (box_measurable r)
  rw [packed_box_eq]
  exact density_integrable (toCommonRow r) hr

theorem rowDensitySum_integrable (xs : List FourthWireRow)
    (h : ∀ r ∈ xs, integerGeometryAccept (toCommonRow r) = true) :
    Integrable (rowDensitySum xs) := by
  induction xs with
  | nil =>
    change Integrable (0 : Point → ℝ)
    exact integrable_zero Point ℝ volume
  | cons r xs ih =>
    have hr := rowIndicator_integrable r (h r List.mem_cons_self)
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    change Integrable (rowIndicator r + rowDensitySum xs)
    exact hr.add hh

private theorem integral_rowDensitySum (xs : List FourthWireRow)
    (h : ∀ r ∈ xs, integerGeometryAccept (toCommonRow r) = true) :
    (∫ t, rowDensitySum xs t) = (xs.map fun r => limitingRowIntegral (toCommonRow r)).sum := by
  induction xs with
  | nil => simp [rowDensitySum]
  | cons r xs ih =>
    have hh := fun x hx => h x (List.mem_cons_of_mem r hx)
    change (∫ t, rowIndicator r t + rowDensitySum xs t) = limitingRowIntegral (toCommonRow r) + _
    rw [integral_add (rowIndicator_integrable r (h r List.mem_cons_self))
      (rowDensitySum_integrable xs hh), ih hh, rowIndicator, integral_indicator (box_measurable r),
      packed_box_eq]
    rfl

theorem prefix_floor_sum_le_integrated_density {n : ℕ} (hn : n ≤ 1500) :
    ((((originalFourthWireRows.take n).map
      (fun r => rowUnits stored (toCommonRow r))).sum : ℤ) : ℝ) / 2^80 ≤
      ∫ t, rowDensitySum (originalFourthWireRows.take n) t := by
  rw [integral_rowDensitySum _ (fun _ hr => checked_prefix_row hn hr)]
  exact original_prefix_floor_sum_le hn

private theorem rowDensitySum_at_mem (xs : List FourthWireRow)
    (hs : xs.Pairwise Sep) (r : FourthWireRow) (hr : r ∈ xs) {t : Point} (ht : t ∈ box r) :
    rowDensitySum xs t = density (toCommonRow r) t := by
  induction xs with
  | nil => simp at hr
  | cons x xs ih =>
    have hs' := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hr with he | hr
    · subst x
      have hz : ∀ y ∈ xs, rowIndicator y t = 0 := by
        intro y hy
        exact indicator_of_notMem (fun hy' => Set.disjoint_left.mp (hs'.1 y hy) ht hy') _
      have hsum : (xs.map fun y => rowIndicator y t).sum = 0 := by
        suffices aux : ∀ ys : List FourthWireRow, (∀ y ∈ ys, rowIndicator y t = 0) →
            (ys.map fun y => rowIndicator y t).sum = 0 from aux xs hz
        intro ys
        induction ys with
        | nil => simp
        | cons y ys ih' =>
          intro h
          simp only [List.map_cons, List.sum_cons, h y List.mem_cons_self, zero_add]
          exact ih' (fun z hz => h z (List.mem_cons_of_mem y hz))
      change rowIndicator r t + (xs.map fun y => rowIndicator y t).sum = _
      rw [hsum, rowIndicator, indicator_of_mem ht, add_zero]
    · have hnot : t ∉ box x := fun hx => Set.disjoint_left.mp (hs'.1 r hr) hx ht
      have hx0 : rowIndicator x t = 0 := indicator_of_notMem hnot _
      change rowIndicator x t + rowDensitySum xs t = _
      rw [hx0, zero_add]
      exact ih hs'.2 hr

/-- On the checked original prefix, the exact disjoint row-density sum is
pointwise bounded by the genuine unbuffered original archive envelope. -/
theorem prefix_rowDensitySum_le_archiveDensity_of_pairwise {n : ℕ} (hn : n ≤ 1500)
    (hsep : (originalFourthWireRows.take n).Pairwise Sep) {t : Point}
    (ht : ∃ r ∈ originalFourthWireRows.take n, t ∈ box r) :
    rowDensitySum (originalFourthWireRows.take n) t ≤ archiveDensity t := by
  obtain ⟨r, hr, htr⟩ := ht
  rw [rowDensitySum_at_mem _ hsep r hr htr]
  exact row_density_le_archiveDensity r
    (P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 r
      ((List.take_sublist_take_left hn).subset hr)) htr

theorem prefix512_rowDensitySum_le_archiveDensity {n : ℕ} (hn : n ≤ 512) {t : Point}
    (ht : ∃ r ∈ originalFourthWireRows.take n, t ∈ box r) :
    rowDensitySum (originalFourthWireRows.take n) t ≤ archiveDensity t :=
  prefix_rowDensitySum_le_archiveDensity_of_pairwise (hn.trans (by decide))
    (List.Pairwise.sublist (List.take_sublist_take_left hn)
      P1OriginalFourthRootPartition.prefix512_halfOpen_disjoint) ht

end
end ImbalancedChen.P1OriginalFourthPrefixPhysicalGain
