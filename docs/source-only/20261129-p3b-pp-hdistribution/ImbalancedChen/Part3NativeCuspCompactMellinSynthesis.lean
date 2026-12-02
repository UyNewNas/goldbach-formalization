import ImbalancedChen.Part3ActualCompactHeightMellin
import ImbalancedChen.Part3NativeAllCuspInitialMajorant
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Mellin inversion on the actual normalized height of every allowed
primitive row. The original positive real-axis Eisenstein series pays the
absolute sum of integrals before the signed-half normalization. -/
namespace ImbalancedChen.Part3.CompactHeightMellinInversion20261027

noncomputable section
open MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap
open SmoothZeroHeightSeedProfiles20261026b

theorem mellinFrequency_continuous (φ : SmoothHeightSeed) (σ : ℝ) :
    Continuous (mellinFrequency φ σ) := (𝓕 (logSchwartz φ σ) : 𝓢(ℝ, ℂ)).continuous

theorem mellinAngular_integrable (φ : SmoothHeightSeed) (σ : ℝ) :
    Integrable (mellinAngular φ σ) := by
  exact (integrable_comp_mul_left_iff (mellinFrequency φ σ)
    (inv_ne_zero (by positivity : 2 * Real.pi ≠ 0))).2
    (𝓕 (logSchwartz φ σ) : 𝓢(ℝ, ℂ)).integrable

end
end ImbalancedChen.Part3.CompactHeightMellinInversion20261027

namespace ImbalancedChen.Part3.NativeCuspCompactMellinSynthesis20261027

noncomputable section
open Set MeasureTheory Complex Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
open NativeAllCuspEisenstein20261026b PrimitiveEisensteinParameterAnalytic
open Gamma0GeneralCuspUnitPeriod20261025a Gamma0GeneralCuspWidth20261025a
open SmoothZeroHeightSeedProfiles20261026b CompactHeightMellinInversion20261027
open HeightMellinUnitary20261026b AngularFourierUnitary20261026b

private def rowHeight (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (z : ℍ)
    (v : AllowedPair N g) : ℝ :=
  ((normalizedScaling N hN g)⁻¹ • ((rowWitness v : SL(2, ℤ)) • z)).im

private theorem exp_rowHeight_eq_seed (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (z : ℍ) (v : AllowedPair N g) (s : ℂ) :
    Complex.exp (s * (Real.log (rowHeight N hN g z v) : ℂ)) =
      widthFactor N g s * complexSeed z v.1 s := by
  rw [rowHeight, allowedRow_height N hN g (rowWitness v) v.1 (Classical.choose_spec v.2),
    widthFactor, complexSeed, ← Complex.exp_add,
    Real.log_div (positiveBase_pos z v.1).ne'
      (Nat.cast_pos.mpr (cuspWidth_pos N hN g)).ne']
  push_cast
  congr 1
  ring

private theorem norm_vertical_exp (σ t u : ℝ) :
    ‖Complex.exp (verticalParameter σ t * (u : ℂ))‖ = Real.exp (σ * u) := by
  simp only [Complex.norm_exp, Complex.mul_re, verticalParameter_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

private theorem single_height_mellin (φ : SmoothHeightSeed) (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    φ.toFun y = (2 * Real.pi)⁻¹ • ∫ t : ℝ,
      mellinAngular φ σ t * Complex.exp (verticalParameter σ t * (Real.log y : ℂ)) := by
  rw [mellinAngular_inversion φ σ hy, angularInverse, angularMeasure, integral_smul_measure]
  rw [ENNReal.toReal_ofReal (by positivity), mul_smul_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change Complex.exp ((σ : ℂ) * (Real.log y : ℂ)) *
    (Complex.exp (Complex.I * (t : ℂ) * (Real.log y : ℂ)) * mellinAngular φ σ t) = _
  rw [← mul_assoc, ← Complex.exp_add, mul_comm]
  have he : (σ : ℂ) * (Real.log y : ℂ) + Complex.I * (t : ℂ) * (Real.log y : ℂ) =
      verticalParameter σ t * (Real.log y : ℂ) := by
    unfold verticalParameter
    ring
  rw [he]

/-- The exact Mellin integral of the original allowed primitive rows,
including the factor one half from their two central signs. -/
theorem native_signed_row_mellin (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (φ : SmoothHeightSeed) (σ : ℝ) (hσ : 1 < σ) (z : ℍ) :
    Summable (fun v : AllowedPair N g => φ.toFun (rowHeight N hN g z v)) ∧
    (1 / 2 : ℂ) * (∑' v : AllowedPair N g, φ.toFun (rowHeight N hN g z v)) =
      (2 * Real.pi)⁻¹ • ∫ t : ℝ, mellinAngular φ σ t * cuspEisenstein N g (verticalParameter σ t) z := by
  let E (v : AllowedPair N g) (t : ℝ) :=
    Complex.exp (verticalParameter σ t * (Real.log (rowHeight N hN g z v) : ℂ))
  let D (v : AllowedPair N g) := Real.exp (σ * Real.log (rowHeight N hN g z v))
  let F (v : AllowedPair N g) (t : ℝ) := mellinAngular φ σ t * E v t
  have hnorm (v : AllowedPair N g) (t : ℝ) : ‖F v t‖ = ‖mellinAngular φ σ t‖ * D v := by
    dsimp only [F, E]
    rw [norm_mul, norm_vertical_exp]
  have hD : Summable D := by
    have hs := (nativeRow_norm_summable N g (σ : ℂ) (by simpa using hσ) z).mul_left
      ‖widthFactor N g (σ : ℂ)‖
    refine hs.congr (fun v => ?_)
    rw [← norm_mul, ← exp_rowHeight_eq_seed N hN g z v,
      ← show verticalParameter σ 0 = (σ : ℂ) by simp [verticalParameter], norm_vertical_exp]
  have hfreq : Continuous (mellinAngular φ σ) :=
    (mellinFrequency_continuous φ σ).comp (continuous_const.mul continuous_id)
  have hF (v : AllowedPair N g) : Integrable (F v) := by
    refine ((mellinAngular_integrable φ σ).norm.mul_const (D v)).mono' ?_ (ae_of_all _ (fun t => (hnorm v t).le))
    exact (hfreq.mul (by unfold E verticalParameter; fun_prop)).aestronglyMeasurable
  have hsum : Summable (fun v : AllowedPair N g => ∫ t : ℝ, ‖F v t‖) := by
    simp_rw [hnorm, integral_mul_const]
    exact hD.mul_left _
  have hv (v : AllowedPair N g) : 0 < rowHeight N hN g z v := UpperHalfPlane.im_pos _
  have hpoint (v : AllowedPair N g) : φ.toFun (rowHeight N hN g z v) =
      (2 * Real.pi)⁻¹ • ∫ t : ℝ, F v t := single_height_mellin φ σ (hv v)
  have hI := (hasSum_integral_of_summable_integral_norm hF hsum).summable
  refine ⟨(hI.const_smul _).congr (fun v => (hpoint v).symm), ?_⟩
  calc
    _ = (2 * Real.pi)⁻¹ • ((1 / 2 : ℂ) * (∑' v : AllowedPair N g, ∫ t : ℝ, F v t)) := by
      simp_rw [hpoint]
      rw [hI.tsum_const_smul, mul_smul_comm]
    _ = (2 * Real.pi)⁻¹ • ∫ t : ℝ, (1 / 2 : ℂ) * ∑' v : AllowedPair N g, F v t := by
      rw [integral_tsum_of_summable_integral_norm hF hsum, integral_const_mul]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      apply ae_of_all
      intro t
      change (1 / 2 : ℂ) * (∑' v, F v t) = mellinAngular φ σ t *
        cuspEisenstein N g (verticalParameter σ t) z
      rw [cuspEisenstein_eq_normalizedRow_sum N hN g]
      simp only [F, tsum_mul_left, E, rowHeight]
      ring

end
end ImbalancedChen.Part3.NativeCuspCompactMellinSynthesis20261027
