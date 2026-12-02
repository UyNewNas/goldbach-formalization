import ImbalancedChen.Part3ActualNativeRGeometric
import ImbalancedChen.Part3ActualContinuousCriticalPrefactor

/-! Comparison of the two original continuous spectral densities for the
same signed packet, using the actual coefficient identity pointwise. -/
namespace ImbalancedChen.Part3.GeometricCriticalEisenstein20261123

noncomputable section
open scoped BigOperators
open Set MeasureTheory
open ActualCuspDenominatorClasses20261110 ActualCriticalCuspEvaluation20261110
open ActualContinuousClassFourier20261110 ActualContinuousCriticalPrefactor20261202

theorem nativeR_packet_density (N : ℕ) [NeZero N] (a : Parameters N)
    (one : Bool) (S : Finset ℤ) (b : ℤ → ℂ) (hS : ∀ n ∈ S, n ≠ 0) (t : ℝ) :
    ‖∑ n ∈ S, b n * printedR a one n t‖ ^ 2 / Real.pi =
      4 * (‖∑ n ∈ S, b n * nativeR a one n t‖ ^ 2 /
        (4 * Real.pi * Real.cosh (Real.pi * t))) := by
  have hsum : (∑ n ∈ S, b n * nativeR a one n t) =
      gammaScale (criticalPoint t) * (∑ n ∈ S, b n * printedR a one n t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [nativeR_eq_geometric a one n (hS n hn) t]
    ring
  have hG : ‖gammaScale (criticalPoint t)‖ ^ 2 = Real.cosh (Real.pi * t) :=
    critical_prefactor_norm_sq t
  rw [hsum, norm_mul, mul_pow, hG]
  field_simp [Real.pi_ne_zero, (Real.cosh_pos (Real.pi * t)).ne']

/-- The frequency cutoff preserves both integrability and the same
constant conversion on the actual spectral band. -/
theorem nativeR_packet_band (N : ℕ) [NeZero N] (a : Parameters N)
    (one : Bool) (S : Finset ℤ) (b : ℤ → ℂ) (hS : ∀ n ∈ S, n ≠ 0) (T : ℝ) :
    let P (t : ℝ) := ‖∑ n ∈ S, b n * printedR a one n t‖ ^ 2 / Real.pi
    let Q (t : ℝ) := ‖∑ n ∈ S, b n * nativeR a one n t‖ ^ 2 /
      (4 * Real.pi * Real.cosh (Real.pi * t))
    (IntegrableOn P (Icc (-T) T) ↔ IntegrableOn Q (Icc (-T) T)) ∧
      (∫ t in Icc (-T) T, P t) = 4 * ∫ t in Icc (-T) T, Q t := by
  dsimp only
  simp_rw [nativeR_packet_density N a one S b hS]
  constructor
  · exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0)) _
  · rw [integral_const_mul]

end
end ImbalancedChen.Part3.GeometricCriticalEisenstein20261123
