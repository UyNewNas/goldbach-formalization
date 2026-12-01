import ImbalancedChen.P1OriginalFourthPrefixPhysical1500

/-! The actual original producer maximum is measurable without fixing an
eligibility pattern. This supplies the measurable factor for comparison
on the genuinely admitted physical rectangles. -/
namespace ImbalancedChen.P1OriginalFourthArchiveMeasurable

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthGuillotineBlocks (box)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow toCommonRow_producer)
open P1OriginalFourthPrefixPhysicalGain (archiveDensity)
open P1OriginalVariableFourthContinuation (producerEligible producerProfile4 profile4
  finiteMax_le finiteMax_seed_le finiteMax_row_le producerProfile4_seed_le)
open OriginalU2CoupledRecurrenceSourceOnly (upper)
open P1OriginalFourthFourSubintervals (upper_differentiable)

private theorem profile_insert (e : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) (seed : ℝ) (r : ProducerRow) (t : Point) :
    producerProfile4 e (insert r rows) licensed seed t =
      max (if producerEligible licensed r t then r.bufferedCandidate e t else seed)
        (producerProfile4 e rows licensed seed t) := by
  unfold producerProfile4 profile4
  apply le_antisymm
  · apply finiteMax_le
    · exact (finiteMax_seed_le rows _ _ _).trans (le_max_right _ _)
    · intro v hv hv'
      rcases Finset.mem_insert.mp hv with rfl | h
      · rw [if_pos hv']
        exact le_max_left _ _
      · exact (finiteMax_row_le rows (fun row => producerEligible licensed row t) (fun row => row.bufferedCandidate e t) seed v h hv').trans (le_max_right _ _)
  · apply max_le
    · by_cases h : producerEligible licensed r t
      · rw [if_pos h]
        exact finiteMax_row_le (insert r rows) (fun row => producerEligible licensed row t) (fun row => row.bufferedCandidate e t) seed
          r (Finset.mem_insert_self _ _) h
      · rw [if_neg h]
        exact finiteMax_seed_le _ _ _ _
    · apply finiteMax_le
      · exact finiteMax_seed_le _ _ _ _
      · intro v hv hv'
        exact finiteMax_row_le (insert r rows) (fun row => producerEligible licensed row t) (fun row => row.bufferedCandidate e t) seed
          v (Finset.mem_insert_of_mem hv) hv'

private theorem measurable_closed_box (r : ProducerRow) : MeasurableSet r.box := by
  change MeasurableSet (Icc (fun i : Fin 4 => (r.lower i : ℝ)) (fun i => (r.upper i : ℝ)))
  exact isClosed_Icc.measurableSet

private theorem measurable_eligible (licensed : ProducerRow → Prop) (r : ProducerRow) :
    MeasurableSet {t : Point | producerEligible licensed r t} := by
  by_cases hr : licensed r
  · simpa [producerEligible, hr] using measurable_closed_box r
  · simp [producerEligible, hr]

private theorem candidate_measurable (r : ProducerRow) (e : ℝ) :
    Measurable (r.bufferedCandidate e) := by
  have h (side : Bool) : Continuous (fun t : Point => (tentPlane r.selected side).eval t) := by
    unfold Affine.eval
    fun_prop
  have hc : Continuous r.candidate := (h false).min (h true)
  exact (hc.sub continuous_const).measurable

theorem measurable_producerProfile4 (e : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) {seed : Point → ℝ} (hseed : Measurable seed) :
    Measurable (fun t => producerProfile4 e rows licensed (seed t) t) := by
  induction rows using Finset.induction_on with
  | empty =>
    convert hseed using 1
    funext t
    unfold producerProfile4 profile4
    exact P1OriginalVariableFourthContinuation.finiteMax_eq_seed_of_outside _ _ _ _ (by simp)
  | @insert r rows _ ih =>
    simp only [profile_insert]
    exact (Measurable.ite (measurable_eligible licensed r) (candidate_measurable r e) hseed).max ih

def rowSupport : List FourthWireRow → Set Point
  | [] => ∅
  | r :: rows => box r ∪ rowSupport rows

theorem mem_rowSupport (rows : List FourthWireRow) (t : Point) :
    t ∈ rowSupport rows ↔ ∃ r ∈ rows, t ∈ box r := by
  induction rows with
  | nil => simp [rowSupport]
  | cons r rows ih => simp [rowSupport, ih, List.mem_cons, or_and_right, exists_or]

theorem measurable_rowSupport (rows : List FourthWireRow) : MeasurableSet (rowSupport rows) := by
  induction rows with
  | nil => exact MeasurableSet.empty
  | cons r rows ih =>
    exact (show MeasurableSet (box r) from measurableSet_logPrimeBox _ _).union ih

private def legalUpper : ℝ → ℝ := (Ioi (1 : ℝ)).piecewise upper (fun _ => 0)

private theorem measurable_legalUpper : Measurable legalUpper := by
  have h : ContinuousOn upper (Ioi (1 : ℝ)) := by
    intro t ht
    exact (upper_differentiable ht).continuousAt.continuousWithinAt
  exact h.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi

theorem archiveDensity_aestronglyMeasurable_on_prefix {n : ℕ} (hn : n ≤ 1500) :
    AEStronglyMeasurable archiveDensity (volume.restrict (rowSupport (originalFourthWireRows.take n))) := by
  let level : Point → ℝ := fun t => producerProfile4 0 originalRows4 originalAdmission4 (oldCap t) t
  have hold := P1OriginalFourthRowGap.old_continuous.measurable
  have hl : Measurable level := measurable_producerProfile4 0 originalRows4 originalAdmission4 hold
  have htotal : Measurable total := by
    unfold total
    fun_prop
  have h3 : Measurable (fun t : Point => t 3) := measurable_pi_apply 3
  have hden : Measurable (fun t : Point => t 0 * t 1 * t 2 * (t 3)^2) := by fun_prop
  have hm : Measurable (fun t : Point =>
      4 * (legalUpper ((oldCap t - total t) / t 3) -
        legalUpper ((level t - total t) / t 3)) / (t 0 * t 1 * t 2 * (t 3)^2)) := by
    have a := measurable_legalUpper.comp ((hold.sub htotal).div h3)
    have b := measurable_legalUpper.comp ((hl.sub htotal).div h3)
    exact (measurable_const.mul (a.sub b)).div hden
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (measurable_rowSupport (originalFourthWireRows.take n))] with t ht
  obtain ⟨r, hr, hbox⟩ := (mem_rowSupport _ _).mp ht
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 r
    ((List.take_sublist_take_left hn).subset hr)
  have hg := originalAdmission4_geometry _ ha
  have ht' : t ∈ r.toProducerRow.box := by
    change t ∈ P1OriginalFourthRowGap.box (toCommonRow r) at hbox
    exact P1OriginalFourthRowGap.box_subset (toCommonRow r) hbox
  have hpos := (r.toProducerRow.ordered hg t ht').2.1
  have hOld := (r.toProducerRow.residual_range hg t ht').1
  have hle : oldCap t ≤ level t := producerProfile4_seed_le _ _ _ _ _
  have hNew := hOld.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right hle (total t)) hpos.le)
  dsimp [level] at hNew
  simp [archiveDensity, level, legalUpper, hOld, hNew]

end
end ImbalancedChen.P1OriginalFourthArchiveMeasurable
