import ImbalancedChen.Part3ActualCompactHeightMellin
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The original centered generator's real incoming wave and the two
height moments used in its native critical-line boundary column. -/

namespace ImbalancedChen.Part3.ActualIncompleteEisensteinTransform20261110

noncomputable section
open Set MeasureTheory
open ActualInfinityCuspAnnihilator20261026b

def moment (ψ : HeightSeed) (s : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y) * (y : ℂ)^s)

theorem moment_integrable (ψ : HeightSeed) (s : ℂ) :
    IntegrableOn (fun y : ℝ => ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y) * (y : ℂ)^s)) (Ioi 0) := by
  let F := fun y : ℝ => ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y) * (y : ℂ)^s)
  have H : ContinuousOn F (tsupport ψ.toFun) :=
    ((continuousOn_id.inv₀ (fun y hy => (ψ.positive hy).ne')).pow 2).smul
      (ψ.continuous.star.continuousOn.mul (fun y hy =>
        (Complex.continuousAt_ofReal_cpow_const y s (.inr (ψ.positive hy).ne')).continuousWithinAt))
  have K : Function.support F ⊆ tsupport ψ.toFun := by
    intro y hy
    by_contra e
    exact hy (by simp [F, image_eq_zero_of_notMem_tsupport e])
  exact ((integrableOn_iff_integrable_of_support_subset K).mp
    (ContinuousOn.integrableOn_compact ψ.compact H)).integrableOn

end
end ImbalancedChen.Part3.ActualIncompleteEisensteinTransform20261110

namespace ImbalancedChen.Part3.ActualIncompleteMellinFactors20261110

noncomputable section
open Set Filter MeasureTheory Complex
open ActualInfinityCuspAnnihilator20261026b SmoothZeroHeightSeedProfiles20261026b
open ActualIncompleteEisensteinTransform20261110 CompactHeightMellinInversion20261027

def heightMellin (ψ : HeightSeed) (s : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (-s * (u : ℂ)) * ψ.toFun (Real.exp u)

private def conjugateSeed (ψ : HeightSeed) : HeightSeed where
  toFun := fun y => star (ψ.toFun y)
  continuous := ψ.continuous.star
  compact := ψ.compact.comp_left (by simp)
  positive := (tsupport_comp_subset (g := fun c : ℂ => star c) (by simp) ψ.toFun).trans ψ.positive

theorem heightMellin_angular (ψ : SmoothHeightSeed) (σ t : ℝ) :
    heightMellin ψ.toHeightSeed ((σ : ℂ) + (t : ℂ) * Complex.I) = mellinAngular ψ σ t :=
  (mellinAngular_literal ψ σ t).symm

private theorem exp_substitution (f : ℝ → ℂ) :
    (∫ y in Ioi (0 : ℝ), f y) = ∫ u : ℝ, Real.exp u • f (Real.exp u) := by
  simpa only [image_univ, Real.range_exp, setIntegral_univ, abs_of_pos (Real.exp_pos _)] using
    integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn f

private theorem jacobian_power (u : ℝ) (s : ℂ) :
    ((Real.exp u : ℝ) : ℂ) * (((Real.exp u : ℝ) : ℂ)⁻¹)^2 * ((Real.exp u : ℝ) : ℂ)^s =
      Complex.exp (-(1 - s) * (u : ℂ)) := by
  have hn : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  rw [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp,
    show ((Real.exp u : ℝ) : ℂ) * (((Real.exp u : ℝ) : ℂ)⁻¹)^2 =
        ((Real.exp u : ℝ) : ℂ)⁻¹ by field_simp]
  rw [Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

private theorem moment_eq_laplace (ψ : HeightSeed) (s : ℂ) :
    moment ψ s = heightMellin (conjugateSeed ψ) (1 - s) := by
  rw [moment, exp_substitution, heightMellin]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  change Real.exp u • (((Real.exp u)⁻¹^2 : ℝ) •
    (star (ψ.toFun (Real.exp u)) * ((Real.exp u : ℝ) : ℂ)^s)) = _
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv, conjugateSeed]
  rw [← jacobian_power]
  ring

theorem moment_conjugated (ψ : HeightSeed) (s : ℂ) :
    moment ψ s = star (heightMellin ψ (1 - star s)) := by
  rw [moment_eq_laplace, heightMellin, heightMellin, Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  simp [conjugateSeed, ← Complex.exp_conj]

end
end ImbalancedChen.Part3.ActualIncompleteMellinFactors20261110

namespace ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110

noncomputable section
open MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap
open SmoothZeroHeightSeedProfiles20261026b CompactHeightMellinInversion20261027
open ActualIncompleteEisensteinTransform20261110 ActualIncompleteMellinFactors20261110

def wave (ψ : SmoothHeightSeed) (t : ℝ) : ℂ := mellinAngular ψ (1 / 2) t

theorem wave_L2 (ψ : SmoothHeightSeed) : MemLp (wave ψ) 2 := by
  let C := (2 * Real.pi)⁻¹
  let F := (𝓕 (logSchwartz ψ (1 / 2)) : 𝓢(ℝ, ℂ))
  have HC : C ≠ 0 := inv_ne_zero (by positivity)
  have H := (memLp_two_iff_integrable_sq_norm F.continuous.aestronglyMeasurable).mp (F.memLp 2)
  change MemLp (fun t : ℝ => F (C * t)) 2
  exact (memLp_two_iff_integrable_sq_norm
    (F.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mpr
    ((integrable_comp_mul_left_iff (fun ξ : ℝ => ‖F ξ‖^2) HC).mpr H)

/-- The incoming and reflected moments of the literal compact seed
in the original boundary-column convention. -/
theorem critical_seed_moments (ψ : SmoothHeightSeed) (t : ℝ) :
    moment ψ.toHeightSeed ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = star (wave ψ t) ∧
    moment ψ.toHeightSeed (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) = star (wave ψ (-t)) := by
  have E : 1 - star ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
    simp
    ring
  have J : 1 - star (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    simp
  have H (t : ℝ) : heightMellin ψ.toHeightSeed ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = wave ψ t := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, wave] using
      heightMellin_angular ψ (1 / 2) t
  rw [moment_conjugated, moment_conjugated _ (1 - _), E, J, H, H]
  exact ⟨rfl, rfl⟩

end
end ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110

namespace ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112

noncomputable section
open MeasureTheory
open AngularFourierUnitary20261026b HeightMellinUnitary20261026b
open SmoothZeroHeightSeedProfiles20261026b CompactHeightMellinInversion20261027
open ActualIncompleteCriticalColumns20261110

def logVector (ψ : SmoothHeightSeed) : RealL2 :=
  ((logSchwartz ψ (1 / 2)).memLp 2).toLp (logSchwartz ψ (1 / 2))

def waveVector (ψ : SmoothHeightSeed) : AngularL2 := angularFourierUnitary (logVector ψ)

theorem waveVector_ae (ψ : SmoothHeightSeed) :
    waveVector ψ =ᵐ[angularMeasure] wave ψ := by
  change angularFourierUnitary ((logSchwartz ψ (1 / 2)).toLp 2) =ᵐ[angularMeasure] wave ψ
  apply (angularFourierUnitary_schwartz_ae _).trans
  exact ae_of_all _ (fun t => (mellinAngular_eq_angularTransform ψ (1 / 2) t).symm)

end
end ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112
