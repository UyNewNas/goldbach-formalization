import ImbalancedChen.Part3NormalizedCuspHighTailMeasure
import ImbalancedChen.Part3CanonicalHighStripRawEnergy
import ImbalancedChen.Part3Gamma0CompactQuotientLocalLp
import Mathlib.MeasureTheory.Function.L2Space

/-!
The actual quotient L² pulls back to the original physical Fourier
period cell at every positive height and in every integral cusp frame.
-/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a

namespace ImbalancedChen.Part3.UpperRectangleMollifierGeometry20261026b

def upperRectangle (L R a b : ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ Icc L R ∧ z.im ∈ Icc a b}

theorem upperRectangle_isCompact (L R a b : ℝ) (ha : 0 < a) :
    IsCompact (upperRectangle L R a b) := by
  let lift : (ℝ × ℝ) → UpperHalfPlane := fun p =>
    ⟨⟨p.1, max a p.2⟩, ha.trans_le (le_max_left _ _)⟩
  have hc : Continuous lift := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : ℝ × ℝ => (⟨p.1, max a p.2⟩ : ℂ))
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_const.max continuous_snd)).mul
        continuous_const)
  have he : lift '' (Icc L R ×ˢ Icc a b) = upperRectangle L R a b := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change p.1 ∈ Icc L R ∧ max a p.2 ∈ Icc a b
      rw [max_eq_right hp.2.1]
      exact hp
    · intro hz
      refine ⟨(z.re, z.im), hz, ?_⟩
      apply UpperHalfPlane.coe_injective
      apply Complex.ext
      · rfl
      · change max a z.im = z.im
        exact max_eq_right hz.2.1
  rw [← he]
  exact (isCompact_Icc.prod isCompact_Icc).image hc

end ImbalancedChen.Part3.UpperRectangleMollifierGeometry20261026b

namespace ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b

open NormalizedCuspCompactQuotientLp20261026b Gamma0CompactQuotientLocalLp20261025a
open UpperRectangleMollifierGeometry20261026b ActualCuspStripCutoff20261025a
open ActualQuotientHighStripL220261026a CanonicalHighStripRawEnergy20261026b
open MaassWeightedCoordinateL220261024zz ActualMaassFourierODE20261026a
attribute [local instance] Measure.Subtype.measureSpace

/-- The quotient square norm supplies the raw physical strip energy of its
actual normalized lift for every positive height. -/
theorem normalized_cusp_quotient_raw_strip_energy (N : ℕ) [NeZero N] (hN : 0 < N)
    (g : SL(2, ℤ)) (U : Gamma0OrbitSpace N → ℂ)
    (hU : MemLp U 2 (carrierPushforward N)) {Y : ℝ} (hY : 0 < Y) :
    Integrable (fun p : PeriodCell × ℝ =>
      p.2⁻¹^2 * ‖chartPullback (U ∘ normalizedCuspQuotientMap N hN g) (p.1, p.2)‖^2)
      ((volume : Measure PeriodCell).prod (volume.restrict (Ioi Y))) := by
  let F := U ∘ normalizedCuspQuotientMap N hN g
  have hF : MemLp F 2 ((volume : Measure ℍ).restrict (highWidthStrip 1 2)) :=
    (hU.mono_measure Measure.restrict_le_self).comp_measurePreserving
      (normalizedHighCusp_measurePreserving N hN g (by norm_num : (1 : ℝ) < 2))
  let A := upperRectangle 0 1 Y 2
  have hImg : IsCompact (frameAction N hN g '' A) :=
    (upperRectangle_isCompact 0 1 Y 2 hY).image (continuous_const_smul _)
  have hcompact : MemLp F 2 ((volume : Measure ℍ).restrict A) :=
    (quotient_memLp_pullback_compact N hImg hU).comp_measurePreserving
      (frameAction_restrict_measurePreserving N hN g A)
  have hnormCompact : IntegrableOn (fun z => ‖F z‖^2) A :=
    hcompact.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hnormTail : IntegrableOn (fun z => ‖F z‖^2) (highWidthStrip 1 2) :=
    hF.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hhigh : IntegrableOn (fun z => ‖F z‖^2) (actualHighStrip Y) :=
    (hnormCompact.union hnormTail).mono_set (by
        intro z hz
        by_cases hle : z.im ≤ 2
        · exact Or.inl ⟨⟨hz.2.1, hz.2.2.le⟩, hz.1.le, hle⟩
        · exact Or.inr ⟨hz.2, (lt_of_not_ge hle).le⟩)
  exact canonical_high_strip_raw_energy F hY.le hhigh

end ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b
