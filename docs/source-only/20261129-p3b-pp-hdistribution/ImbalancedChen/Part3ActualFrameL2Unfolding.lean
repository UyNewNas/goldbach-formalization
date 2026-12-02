import ImbalancedChen.Part3Gamma0CompactQuotientLocalLp
import ImbalancedChen.Part3OriginalPoincareFrame
import ImbalancedChen.Part3CanonicalHyperbolicChartMeasure

/-! Actual quotient pairing for the compact half-open strip seed against
an arbitrary quotient L² representative in either original frame. -/
namespace ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b

noncomputable section
open Set MeasureTheory Filter Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0CompactQuotientLocalLp20261025a
open Gamma0EffectiveActionKernel20261024z Gamma0EffectiveFiniteUnfolding20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a
open Gamma0ComplexL1PoincareUnfolding20261025a Gamma0GeneralCuspUnitPeriod20261025a
open GammaInfinityTranslationStrip20261025a CompactCuspParabolicL220261025a
open ActualInfinityKloostermanSeed20261025a

private theorem physical_seed_mem (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) {z : ℍ} (hz : physicalFrameSeed N hN g m ψ z ≠ 0) :
    z ∈ (fun w : ℍ => normalizedScaling N hN g • w) '' cuspSupportK ψ := by
  refine ⟨(normalizedScaling N hN g)⁻¹ • z, cuspStripSeed_support_subset m ψ hz, ?_⟩
  exact smul_inv_smul _ _

private theorem frame_pair_integrable (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0 : ℝ))
    (U : Gamma0OrbitSpace N → ℂ) (hU : MemLp U 2 (carrierPushforward N)) :
    Integrable (fun z => star (physicalFrameSeed N hN g m ψ z) * U (orbitProjection N z)) := by
  let K := (fun w : ℍ => normalizedScaling N hN g • w) '' cuspSupportK ψ
  have hK : IsCompact K := (cuspSupportK_isCompact ψ hc hp).image (continuous_const_smul _)
  have support : Function.support (fun z => star (physicalFrameSeed N hN g m ψ z) * U (orbitProjection N z)) ⊆ K := by
    intro z hz
    exact physical_seed_mem N hN g m ψ (fun he => hz (by simp [he]))
  apply (integrableOn_iff_integrable_of_support_subset support).mp
  let : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  have hloc : IntegrableOn (fun z => U (orbitProjection N z)) K :=
    (quotient_memLp_pullback_compact N hK hU).integrable (by norm_num)
  have hseed : Measurable (physicalFrameSeed N hN g m ψ) :=
    (cuspStripSeed_measurable m ψ hψ).comp
      (continuous_const_smul ((normalizedScaling N hN g)⁻¹)).measurable
  obtain ⟨C, _, hC⟩ := cuspStripSeed_bound m ψ hψ hc
  apply (hloc.norm.const_mul C).mono' (hseed.aestronglyMeasurable.star.mul hloc.aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  change ‖star (physicalFrameSeed N hN g m ψ z) * U (orbitProjection N z)‖ ≤ _
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

private theorem frame_pair_trace (N : ℕ) (f : ℍ → ℂ) (U : Gamma0OrbitSpace N → ℂ) (z : ℍ) :
    complexSeedTrace N (fun w => star (f w) * U (orbitProjection N w)) z =
      star (complexSeedTrace N f z) * U (orbitProjection N z) := by
  unfold complexSeedTrace translatedSeed
  calc
    _ = ∑' q : effectiveGamma0 N, star (f (effectiveMatrixAction N q z)) * U (orbitProjection N z) := by
      apply tsum_congr
      intro q
      change star (f (effectiveMatrixAction N q z)) * U (orbitProjection N (effectiveRepresentative N q • z)) = _
      rw [orbitProjection_smul N (effectiveRepresentative N q)]
    _ = _ := by rw [tsum_mul_right, ← tsum_star]

private theorem frame_action_preserving (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) :
    MeasurePreserving (fun z : ℍ => normalizedScaling N hN g • z) volume volume := by
  change MeasurePreserving (fun z : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN g) • z)
    volume volume
  exact measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN g)) volume

private theorem frame_action_embedding (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) :
    MeasurableEmbedding (fun z : ℍ => normalizedScaling N hN g • z) := by
  exact measurableEmbedding_const_smul (α := ℍ) (Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN g))

theorem framePoincare_pairing_eq_strip (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ)) (m : ℤ)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0 : ℝ))
    (U : Gamma0OrbitSpace N → ℂ) (hU : MemLp U 2 (carrierPushforward N)) :
    let F := fun z : ℍ => star (cuspStripSeed m ψ z) * U (orbitProjection N (normalizedScaling N hN g • z))
    Integrable F ∧
      (∫ q, star (complexPoincare N (physicalFrameSeed N hN g m ψ) q) * U q ∂carrierPushforward N) = ∫ z, F z := by
  let f := physicalFrameSeed N hN g m ψ
  let A := fun z : ℍ => star (f z) * U (orbitProjection N z)
  have hA : Integrable A := frame_pair_integrable N hN g m ψ hψ hc hp U hU
  let S := fun z : ℍ => normalizedScaling N hN g • z
  have hS := frame_action_preserving N hN g
  have e : A ∘ S = fun z => star (cuspStripSeed m ψ z) * U (orbitProjection N (S z)) := by
    funext z
    simp only [Function.comp_apply, A, f, S, physicalFrameSeed, inv_smul_smul]
  have hpair : complexPoincare N A =ᵐ[carrierPushforward N]
      fun q => star (complexPoincare N f q) * U q := by
    change ∀ᵐ q ∂carrierPushforward N, complexPoincare N A q = star (complexPoincare N f q) * U q
    rw [← reducedProjection_map_measure N, (reducedProjection_measurableEmbedding N).ae_map_iff]
    exact ae_of_all _ (fun z => by
      rw [complexPoincare_projection, complexPoincare_projection]
      exact frame_pair_trace N f U z)
  refine ⟨e ▸ hS.integrable_comp_of_integrable hA, ?_⟩
  calc
    _ = ∫ q, complexPoincare N A q ∂carrierPushforward N := integral_congr_ae hpair.symm
    _ = ∫ z : ℍ, A z := complex_poincare_unfolding N A hA
    _ = ∫ z : ℍ, A (S z) := (hS.integral_comp (frame_action_embedding N hN g) A).symm
    _ = _ := by
      change integral volume (A ∘ S) = _
      rw [e]

end
end ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b
