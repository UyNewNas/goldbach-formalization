import ImbalancedChen.Part3AngularFourierSchwartz

/-! The original compact positive-height zero-mode profiles and their
literal logarithmic Mellin wave in the actual angular space. -/

open scoped ContDiff

namespace ImbalancedChen.Part3.ActualInfinityCuspAnnihilator20261026b

/-- Actual admissible zero-frequency height seeds. -/
structure HeightSeed where
  toFun : ℝ → ℂ
  continuous : Continuous toFun
  compact : HasCompactSupport toFun
  positive : tsupport toFun ⊆ Set.Ioi (0 : ℝ)

end ImbalancedChen.Part3.ActualInfinityCuspAnnihilator20261026b

namespace ImbalancedChen.Part3.SmoothZeroHeightSeedProfiles20261026b

open ActualInfinityCuspAnnihilator20261026b

structure SmoothHeightSeed extends HeightSeed where
  cinfty : ContDiff ℝ ∞ toFun

end ImbalancedChen.Part3.SmoothZeroHeightSeedProfiles20261026b

namespace ImbalancedChen.Part3.CompactHeightMellinInversion20261027

noncomputable section
open Set MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap
open SmoothZeroHeightSeedProfiles20261026b
open HeightMellinUnitary20261026b

def tiltedLogProfile (ψ : SmoothHeightSeed) (σ u : ℝ) : ℂ :=
  Complex.exp (-(σ : ℂ) * (u : ℂ)) * ψ.toFun (Real.exp u)

private theorem tiltedLogProfile_contDiff (ψ : SmoothHeightSeed) (σ : ℝ) :
    ContDiff ℝ ∞ (tiltedLogProfile ψ σ) :=
  (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul
    (ψ.cinfty.comp Real.contDiff_exp)

private theorem tiltedLogProfile_compact (ψ : SmoothHeightSeed) (σ : ℝ) :
    HasCompactSupport (tiltedLogProfile ψ σ) := by
  let K := Real.log '' tsupport ψ.toFun
  have hK : IsCompact K := ψ.compact.image_of_continuousOn
    (fun y hy => (Real.continuousAt_log (ψ.positive hy).ne').continuousWithinAt)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro u hu
  refine ⟨Real.exp u, subset_tsupport _ ?_, Real.log_exp u⟩
  intro h
  exact hu (by simp only [tiltedLogProfile, h, mul_zero])

def logSchwartz (ψ : SmoothHeightSeed) (σ : ℝ) : 𝓢(ℝ, ℂ) :=
  (tiltedLogProfile_compact ψ σ).toSchwartzMap (tiltedLogProfile_contDiff ψ σ)

@[simp] theorem logSchwartz_apply (ψ : SmoothHeightSeed) (σ u : ℝ) :
    logSchwartz ψ σ u = tiltedLogProfile ψ σ u := rfl

def mellinFrequency (ψ : SmoothHeightSeed) (σ ξ : ℝ) : ℂ :=
  (𝓕 (logSchwartz ψ σ) : 𝓢(ℝ, ℂ)) ξ

def mellinAngular (ψ : SmoothHeightSeed) (σ t : ℝ) : ℂ :=
  mellinFrequency ψ σ ((2 * Real.pi)⁻¹ * t)

theorem mellinAngular_eq_angularTransform (ψ : SmoothHeightSeed) (σ t : ℝ) :
    mellinAngular ψ σ t = angularTransform (logSchwartz ψ σ) t := by
  rw [angularTransform_eq_fourier, mellinAngular, mellinFrequency, SchwartzMap.fourier_coe]
  rw [div_eq_inv_mul]

theorem mellinAngular_literal (ψ : SmoothHeightSeed) (σ t : ℝ) :
    mellinAngular ψ σ t =
      ∫ u : ℝ, Complex.exp (-((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) *
        ψ.toFun (Real.exp u) := by
  rw [mellinAngular_eq_angularTransform, angularTransform]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  change Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) * logSchwartz ψ σ u =
    Complex.exp (-((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) * ψ.toFun (Real.exp u)
  rw [logSchwartz_apply, tiltedLogProfile, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem mellinAngular_inversion (ψ : SmoothHeightSeed) (σ : ℝ) {y : ℝ} (hy : 0 < y) :
    ψ.toFun y =
      Complex.exp ((σ : ℂ) * (Real.log y : ℂ)) * angularInverse (mellinAngular ψ σ) (Real.log y) := by
  rw [show mellinAngular ψ σ = angularTransform (logSchwartz ψ σ) from
    funext (mellinAngular_eq_angularTransform ψ σ), angularInverse_angularTransform_schwartz,
    logSchwartz_apply, tiltedLogProfile, Real.exp_log hy, ← mul_assoc, ← Complex.exp_add]
  have h : (σ : ℂ) * ↑(Real.log y) + -(σ : ℂ) * ↑(Real.log y) = 0 := by ring
  rw [h, Complex.exp_zero, one_mul]

end
end ImbalancedChen.Part3.CompactHeightMellinInversion20261027
