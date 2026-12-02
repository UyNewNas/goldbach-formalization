import ImbalancedChen.Part3ActualCompactHeightMellinMoments
import ImbalancedChen.Part3ActualFrameL2Fourier
import ImbalancedChen.Part3ActualQuotientConstantL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Batteries.Tactic.OpenPrivate

/-! The original arbitrary-frame compact zero-mode vector and the
physical residue of its Mellin Gram on the same quotient. -/

namespace ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open Gamma0GeneralCuspUnitPeriod20261025a Gamma0ComplexL1PoincareUnfolding20261025a
open NormalizedCuspCompactPoincare20261026b CompactCuspParabolicL220261025a
open ActualInfinityCuspAnnihilator20261026b
open private bounded_measurable_compact_seed_memLp_two from ImbalancedChen.Part3CompactCuspParabolicL2

private theorem frameZeroSeed_memLp_two
    (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ)) (ψ : HeightSeed) :
    MemLp (complexPoincare N (physicalFrameSeed N hN g 0 ψ.toFun)) 2 (carrierPushforward N) := by
  let S := normalizedScaling N hN g
  let f := physicalFrameSeed N hN g 0 ψ.toFun
  let K := (fun z : ℍ => S • z) '' cuspSupportK ψ.toFun
  have hK : IsCompact K :=
    (cuspSupportK_isCompact ψ.toFun ψ.compact ψ.positive).image (continuous_const_smul S)
  have hSupp : Function.support f ⊆ K := by
    intro z hz
    exact ⟨S⁻¹ • z, cuspStripSeed_support_subset 0 ψ.toFun hz, smul_inv_smul S z⟩
  have hS : MeasurePreserving (fun z : ℍ => S⁻¹ • z) volume volume := by
    change MeasurePreserving (fun z : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ S⁻¹ • z) volume volume
    exact measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ S⁻¹) volume
  have hf : Integrable f :=
    hS.integrable_comp_of_integrable
      (cuspStripSeed_integrable 0 ψ.toFun ψ.continuous ψ.compact ψ.positive)
  obtain ⟨B, hB, hBound⟩ := cuspStripSeed_bound 0 ψ.toFun ψ.continuous ψ.compact
  exact bounded_measurable_compact_seed_memLp_two N f hf hK hSupp B hB (fun z => hBound (S⁻¹ • z))

def frameZeroSeedL2 (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ)) (ψ : HeightSeed) :
    QuotientL2 N :=
  (frameZeroSeed_memLp_two N hN g ψ).toLp (complexPoincare N (physicalFrameSeed N hN g 0 ψ.toFun))

theorem frameZeroSeedL2_ae (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ)) (ψ : HeightSeed) :
    (frameZeroSeedL2 N hN g ψ : Gamma0OrbitSpace N → ℂ) =ᵐ[carrierPushforward N]
      complexPoincare N (physicalFrameSeed N hN g 0 ψ.toFun) :=
  (frameZeroSeed_memLp_two N hN g ψ).coeFn_toLp

end
end ImbalancedChen.Part3.AllNormalizedCuspAnnihilator20261026b

namespace ImbalancedChen.Part3.ActualIncompleteEisensteinTransform20261110

noncomputable section
open scoped MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ComplexL1PoincareUnfolding20261025a
open NormalizedCuspCompactPoincare20261026b ActualInfinityCuspAnnihilator20261026b

def zeroPoincare (N : ℕ) [NeZero N] (h : SL(2, ℤ)) (ψ : HeightSeed) : Gamma0OrbitSpace N → ℂ :=
  complexPoincare N (physicalFrameSeed N (NeZero.pos N) h 0 ψ.toFun)

end
end ImbalancedChen.Part3.ActualIncompleteEisensteinTransform20261110

namespace ImbalancedChen.Part3.OriginalFrameZeroSeedMellin20261027

noncomputable section
open Set MeasureTheory
open scoped MatrixGroups
open Gamma0QuotientCellPushforward20261025a
open AllNormalizedCuspAnnihilator20261026b SmoothZeroHeightSeedProfiles20261026b
open ActualIncompleteEisensteinTransform20261110

theorem original_frameZeroSeedL2_ae_representative
    (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ)) (ψ : SmoothHeightSeed) :
    (frameZeroSeedL2 N hN g ψ.toHeightSeed : Gamma0OrbitSpace N → ℂ) =ᵐ[carrierPushforward N]
      zeroPoincare N g ψ.toHeightSeed :=
  frameZeroSeedL2_ae N hN g ψ.toHeightSeed

end
end ImbalancedChen.Part3.OriginalFrameZeroSeedMellin20261027

namespace ImbalancedChen.Part3.ActualIncompleteResidualContour20261110

noncomputable section
open Set Filter MeasureTheory
open scoped MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b SmoothZeroHeightSeedProfiles20261026b
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b
open ActualIncompleteEisensteinTransform20261110 ActualIncompleteMellinFactors20261110
open OriginalFrameZeroSeedMellin20261027

private theorem zero_mean (N : ℕ) [NeZero N] (h : SL(2, ℤ)) (ψ : SmoothHeightSeed) :
    (∫ u, star (zeroPoincare N h ψ.toHeightSeed u) ∂carrierPushforward N) = moment ψ.toHeightSeed 0 := by
  have J := framePoincare_pairing_eq_fourier N (NeZero.pos N) h 0 ψ.toFun ψ.continuous ψ.compact ψ.positive
    (fun _ => (1 : ℂ)) (constant_memLp_two N)
  have Y {y : ℝ} (hy : 0 < y) : frameFourier N (NeZero.pos N) h (fun _ => (1 : ℂ)) 0 y = 1 := by
    rw [frameFourier_positive_height _ _ _ _ _ hy, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp
  simp only [mul_one] at J
  rw [zeroPoincare, J, moment]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [Y hy, Complex.cpow_zero, mul_one]

def residue (N : ℕ) [NeZero N] (ψ φ : SmoothHeightSeed) : ℂ :=
  heightMellin φ.toHeightSeed 1 * (((actualVolume N : ℝ) : ℂ)⁻¹ * moment ψ.toHeightSeed 0)

/-- The original scalar residue is the constant-line pairing of the very
same zero-mode generators, in their original order and quotient measure. -/
theorem residue_is_physical (N : ℕ) [NeZero N] (h g : SL(2, ℤ)) (ψ φ : SmoothHeightSeed) :
    residue N ψ φ = inner ℂ (frameZeroSeedL2 N (NeZero.pos N) h ψ.toHeightSeed)
      ((ℂ ∙ constantL2 N).starProjection (frameZeroSeedL2 N (NeZero.pos N) g φ.toHeightSeed)) := by
  let V := frameZeroSeedL2 N (NeZero.pos N) h ψ.toHeightSeed
  let W := frameZeroSeedL2 N (NeZero.pos N) g φ.toHeightSeed
  have Q : (∫ u, W u ∂carrierPushforward N) = heightMellin φ.toHeightSeed 1 := by
    rw [integral_congr_ae (original_frameZeroSeedL2_ae_representative N (NeZero.pos N) g φ)]
    have J := congrArg (starRingEnd ℂ) (zero_mean N g φ)
    simpa only [Complex.star_def, ← integral_conj, Complex.conj_conj, moment_conjugated,
      map_zero, sub_zero] using J
  have H : inner ℂ V (constantL2 N) = moment ψ.toHeightSeed 0 := by
    rw [L2.inner_def, ← zero_mean N h ψ]
    apply integral_congr_ae
    filter_upwards [original_frameZeroSeedL2_ae_representative N (NeZero.pos N) h ψ,
      constantL2_ae N] with u hu hv
    simp only [RCLike.inner_apply', ← Complex.star_def, show V u = _ from hu, hv, mul_one]
  change residue N ψ φ = inner ℂ V ((ℂ ∙ constantL2 N).starProjection W)
  rw [Submodule.starProjection_singleton, constantL2_inner, Q, constantL2_norm_sq,
    inner_smul_right, H, residue, div_eq_mul_inv]
  exact (mul_assoc (heightMellin φ.toHeightSeed 1) ((actualVolume N : ℂ)⁻¹)
    (moment ψ.toHeightSeed 0)).symm

end
end ImbalancedChen.Part3.ActualIncompleteResidualContour20261110
