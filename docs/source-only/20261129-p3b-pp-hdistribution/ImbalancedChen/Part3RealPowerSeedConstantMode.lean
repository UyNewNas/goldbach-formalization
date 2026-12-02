import ImbalancedChen.Part3PowerSeedNonzeroFourierK

/-! The original zero Fourier mode of the real Eisenstein power seed. -/
namespace ImbalancedChen.Part3RealPowerSeedConstantMode

noncomputable section
open Set MeasureTheory
open Part3.PowerSeedFourierLaplaceFubini Part3.PowerSeedNonzeroFourierK

abbrev powerSeed := Part3.PowerSeedGaussianLaplace.powerSeed

def constantFactor (s : ℝ) : ℝ :=
  Real.sqrt Real.pi * Real.Gamma (s - 1 / 2) / Real.Gamma s

theorem integral_powerSeed {s y : ℝ} (hs : 1 / 2 < s) (hy : 0 < y) :
    (∫ x : ℝ, y ^ s / (x ^ 2 + y ^ 2) ^ s) =
      (Real.sqrt Real.pi * Real.Gamma (s - 1 / 2) / Real.Gamma s) * y ^ (1 - s) := by
  have h := powerSeed_fourier_eq_laplace hs hy 0
  have hLap : (∫ t in Ioi (0 : ℝ), (laplaceAmplitude s y t : ℂ) *
      (((Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((Real.pi : ℂ) ^ 2 * ((0 : ℤ) : ℂ) ^ 2) / (t : ℂ)))) =
      (((y ^ s * Real.sqrt Real.pi) *
        (∫ t in Ioi (0 : ℝ), t ^ (s - 3 / 2) * Real.exp (-(y ^ 2 * t))) : ℝ) : ℂ) := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), (((y ^ s * Real.sqrt Real.pi) *
          (t ^ (s - 3 / 2) * Real.exp (-(y ^ 2 * t))) : ℝ) : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simpa only [Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          mul_zero, zero_div, sub_zero] using laplace_fourier_integrand_eq_real s y 0 ht
      _ = _ := by
        rw [integral_complex_ofReal (f := fun t : ℝ => (y ^ s * Real.sqrt Real.pi) *
          (t ^ (s - 3 / 2) * Real.exp (-(y ^ 2 * t)))), integral_const_mul]
  rw [hLap] at h
  simp only [fourierPhase, Int.cast_zero, mul_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul] at h
  rw [integral_complex_ofReal (f := powerSeed s y)] at h
  have hΓ : (∫ t in Ioi (0 : ℝ), t ^ (s - 3 / 2) * Real.exp (-(y ^ 2 * t))) =
      (1 / y ^ 2) ^ (s - 1 / 2) * Real.Gamma (s - 1 / 2) := by
    rw [show s - 3 / 2 = (s - 1 / 2) - 1 by ring]
    exact Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith only [hs]) (sq_pos_of_pos hy)
  have hheight : y ^ s * (1 / y ^ 2) ^ (s - 1 / 2) = y ^ (1 - s) := by
    rw [Real.div_rpow zero_le_one (sq_nonneg y), Real.one_rpow,
      ← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le, one_div, ← div_eq_mul_inv,
      ← Real.rpow_sub hy]
    congr 1
    ring
  change (∫ x : ℝ, powerSeed s y x) = constantFactor s * y ^ (1 - s)
  have hr : (∫ x : ℝ, powerSeed s y x) =
      (y ^ s * Real.sqrt Real.pi) * ((1 / y ^ 2) ^ (s - 1 / 2) *
        Real.Gamma (s - 1 / 2)) / Real.Gamma s := by
    rw [hΓ] at h
    exact_mod_cast h
  rw [hr, ← hheight, constantFactor]
  ring

end
end ImbalancedChen.Part3RealPowerSeedConstantMode
