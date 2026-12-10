import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

namespace ImbalancedChen.P5Z.HBLogFourierSlots
noncomputable section
open Classical MeasureTheory FourierTransform
open scoped BigOperators SchwartzMap FourierTransform RealInnerProductSpace

/-- The actual logarithmic coordinates in the manuscript use the
individual occurrence scales, not the original group products. -/
def logPoint {m : ℕ} (U : Fin m → ℝ) (p : Fin m → ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun a => Real.log ((p a : ℝ) / U a))

private theorem one_phase {n : ℕ} {U : ℝ} (hn : 0 < n) (hU : 0 < U) (t : ℝ) :
    Complex.exp ((↑(t * Real.log ((n : ℝ) / U)) : ℂ) * Complex.I) =
      ((n : ℝ) : ℂ) ^ (Complex.I * (t : ℂ)) *
        Complex.exp (-((Real.log U : ℂ) * (Complex.I * (t : ℂ)))) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnC : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_log hnR.le, ← Complex.exp_add]
  congr 1
  rw [Real.log_div hnR.ne' hU.ne']
  push_cast
  ring

/-- Exact Fourier inversion at the actual positive HB slot coordinates.
The native Fourier convention uses t_a = 2*pi*xi_a, and the U-dependent
phase is retained for every slot. No dimension restriction, no assumed
Fourier inverse identity, no sharp coupled cutoff. The profile must still
be instantiated with the actual manuscript compact extension. -/
theorem inverse_log_slots {m : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (U : Fin m → ℝ) (p : Fin m → ℕ)
    (hU : ∀ a, 0 < U a) (hp : ∀ a, 0 < p a) :
    Integrable (fun ξ => (𝓕 f) ξ) ∧
    f (logPoint U p) =
      ∫ ξ : EuclideanSpace ℝ (Fin m),
        (∏ a : Fin m,
          (((p a : ℝ) : ℂ) ^ (Complex.I * ((2 * Real.pi * ξ a : ℝ) : ℂ)) *
            Complex.exp (-((Real.log (U a) : ℂ) *
              (Complex.I * ((2 * Real.pi * ξ a : ℝ) : ℂ)))))) * (𝓕 f) ξ := by
  refine ⟨(𝓕 f).integrable, ?_⟩
  have hinv : 𝓕⁻ (𝓕 (f : EuclideanSpace ℝ (Fin m) → ℂ)) (logPoint U p) =
      f (logPoint U p) :=
    f.integrable.fourierInv_fourier_eq (𝓕 f).integrable f.continuous.continuousAt
  rw [Real.fourierInv_eq'] at hinv
  rw [← hinv]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [smul_eq_mul]
  congr 1
  have hsum : (↑(2 * Real.pi * inner ℝ ξ (logPoint U p)) : ℂ) * Complex.I =
      ∑ a : Fin m, (↑(2 * Real.pi * ξ a * Real.log ((p a : ℝ) / U a)) : ℂ) *
        Complex.I := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    change (2 : ℂ) * (Real.pi : ℂ) *
      (↑(Real.log ((p a : ℝ) / U a) * ξ a) : ℂ) * Complex.I = _
    push_cast
    ring
  rw [hsum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro a ha
  exact one_phase (hp a) (hU a) (2 * Real.pi * ξ a)

end
end ImbalancedChen.P5Z.HBLogFourierSlots
