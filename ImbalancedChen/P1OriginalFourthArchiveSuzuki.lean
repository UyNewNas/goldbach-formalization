import ImbalancedChen.P1OriginalFourthBufferedArchiveIntegral
import ImbalancedChen.P1OriginalFourthArchiveSeed

/-!
The normalized archived difference and the literal Suzuki residual kernel
have the same physical factor, including the doubled power of the fourth
reciprocal coordinate. The comparison allows a legal historical seed below
the original old cap.
-/
namespace ImbalancedChen.P1OriginalFourthArchiveSuzuki

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
open MathlibNt.SieveTheory
open P2OriginalFourthCapProducerInterface
open P1OriginalFourthArchiveWireSource
open P1OriginalFourthArchiveMeasurable (rowSupport mem_rowSupport measurable_rowSupport)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthArchiveSeed (archiveSeedDensity archiveSeedDensity_antitone_legal)
open P1OriginalFourthBufferedArchiveIntegral (archiveDensityAt archiveDensityAt_integrableOn_prefix exists_buffered_prefix_floor_gain)
open P1OriginalFourthRowQ80Integral (rowUnits)
open P1OriginalFourthN8193 (stored)
open P1OriginalVariableFourthContinuation (producerProfile4)
open OriginalU2CoupledRecurrenceSourceOnly (upper A A_pos)

private def rawProfile (seed : ℝ) (t : Point) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / t 3) *
    suzukiContinuousUpperFactor ((seed - total t) / t 3)

def archiveSuzukiKernel (e seed : ℝ) (t : Point) : ℝ :=
  (rawProfile seed t -
    rawProfile (producerProfile4 e originalRows4 originalAdmission4 seed t) t) *
      ∏ i : Fin 4, 1 / t i

private theorem rawProfile_eq (seed : ℝ) (t : Point) (h3 : 0 < t 3) :
    rawProfile seed t = 4 * upper ((seed - total t) / t 3) / t 3 := by
  have hA : (2 * Real.exp (-Real.eulerMascheroniConstant)) * A = 4 := by
    calc
      _ = 4 * (Real.exp (-Real.eulerMascheroniConstant) *
            Real.exp Real.eulerMascheroniConstant) := by unfold A; ring
      _ = _ := by rw [← Real.exp_add]; simp
  unfold rawProfile upper
  rw [← hA]
  field_simp [A_pos.ne', h3.ne']

theorem archiveSuzukiKernel_eq_archiveSeedDensity (e seed : ℝ) (t : Point)
    (ht : ∀ i, 0 < t i) :
    archiveSuzukiKernel e seed t = archiveSeedDensity e seed t := by
  unfold archiveSuzukiKernel archiveSeedDensity
  rw [rawProfile_eq _ _ (ht 3), rawProfile_eq _ _ (ht 3)]
  have h1 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have h2 : (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 := rfl
  have h3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 := rfl
  simp only [Fin.prod_univ_succ, h1, h2, h3]
  field_simp [(ht 0).ne', (ht 1).ne', (ht 2).ne', (ht 3).ne']
  ring

theorem archiveDensityAt_le_legalSuzukiSeed (e seed : ℝ) (t : Point)
    (ht : ∀ i, 0 < t i) (hseed : seed ≤ oldCap t)
    (hlegal : 1 < (seed - total t) / t 3) :
    archiveDensityAt e t ≤ archiveSuzukiKernel e seed t := by
  rw [archiveSuzukiKernel_eq_archiveSeedDensity e seed t ht]
  change archiveSeedDensity e (oldCap t) t ≤ archiveSeedDensity e seed t
  exact archiveSeedDensity_antitone_legal e seed (oldCap t) hseed t ht hlegal

private theorem coordinates_pos_on_prefix {n : ℕ} (hn : n ≤ 1500) {t : Point}
    (ht : t ∈ rowSupport (originalFourthWireRows.take n)) (i : Fin 4) :
    0 < t i := by
  obtain ⟨raw, hr, hb⟩ := (mem_rowSupport _ _).mp ht
  have ha := P1OriginalFourthManifestDirectGeometry.firstManifest_prefix_admitted.2 raw
    ((List.take_sublist_take_left hn).subset hr)
  change t ∈ P1OriginalFourthRowGap.box (toCommonRow raw) at hb
  have h := raw.toProducerRow.ordered (originalAdmission4_geometry _ ha) t
    (P1OriginalFourthRowGap.box_subset (toCommonRow raw) hb)
  have h3 := h.2.1
  have h2 := h3.trans_le h.2.2
  have h1 := h2.trans_le h.1.2.1
  have h0 := h1.trans_le h.1.2.2.1
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem exists_buffered_prefix_floor_gain_suzuki {n : ℕ} (hn : n ≤ 1500)
    (η : ℝ) (hη : 0 < η) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 ≤ e → e < e₀ →
      ((((originalFourthWireRows.take n).map
        (fun r => rowUnits stored (toCommonRow r))).sum : ℤ) : ℝ) / 2^80 - η <
        ∫ t in rowSupport (originalFourthWireRows.take n), archiveSuzukiKernel e (oldCap t) t := by
  obtain ⟨e₀, he₀, h⟩ := exists_buffered_prefix_floor_gain hn η hη
  refine ⟨e₀, he₀, fun e he hs => (h e he hs).trans_eq ?_⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurable_rowSupport (originalFourthWireRows.take n))] with t ht
  change archiveSeedDensity e (oldCap t) t = archiveSuzukiKernel e (oldCap t) t
  exact (archiveSuzukiKernel_eq_archiveSeedDensity e (oldCap t) t
    (coordinates_pos_on_prefix hn ht)).symm

/-- On the checked physical rows a legal historical seed can be used in
the true Suzuki integral without losing any of the buffered prefix bound. -/
theorem exists_buffered_prefix_floor_gain_legal_seeds {n : ℕ} (hn : n ≤ 1500)
    (η : ℝ) (hη : 0 < η) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 ≤ e → e < e₀ → ∀ seed : Point → ℝ,
      (∀ t ∈ rowSupport (originalFourthWireRows.take n),
        seed t ≤ oldCap t ∧ 1 < (seed t - total t) / t 3) →
      IntegrableOn (fun t => archiveSuzukiKernel e (seed t) t) (rowSupport (originalFourthWireRows.take n)) →
      ((((originalFourthWireRows.take n).map
        (fun r => rowUnits stored (toCommonRow r))).sum : ℤ) : ℝ) / 2^80 - η <
        ∫ t in rowSupport (originalFourthWireRows.take n), archiveSuzukiKernel e (seed t) t := by
  obtain ⟨e₀, he₀, h⟩ := exists_buffered_prefix_floor_gain hn η hη
  refine ⟨e₀, he₀, fun e he he' seed hseed hi => (h e he he').trans_le ?_⟩
  apply setIntegral_mono_on (archiveDensityAt_integrableOn_prefix hn he) hi
    (measurable_rowSupport _)
  intro t ht
  exact archiveDensityAt_le_legalSuzukiSeed e (seed t) t
    (coordinates_pos_on_prefix hn ht) (hseed t ht).1 (hseed t ht).2

end
end ImbalancedChen.P1OriginalFourthArchiveSuzuki
