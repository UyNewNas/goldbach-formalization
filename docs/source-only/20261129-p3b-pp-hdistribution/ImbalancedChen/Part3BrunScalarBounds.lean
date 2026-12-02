import AnalyticNumberTheory.Mertens.PartialSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Scalar bounds for the growing Brun rank

These are the scalar parts of the rough-slot and long-interval
normalization proofs. They depend on Mertens' estimate and the
logarithm asymptotics.
-/

namespace ImbalancedChen.Part3.BrunScalarBounds

noncomputable section
open Classical Filter Finset Topology AnalyticNumberTheory.Mertens
open scoped BigOperators

/-- A genuine power gap pays a fixed real logarithmic power.  This
scalar threshold has no coefficient, modulus or interval parameter. -/
theorem eventually_const_mul_log_rpow_le_rpow
    (c A xi : ℝ) (hxi : 0 < xi) :
    ∀ᶠ x : ℝ in atTop, c * (Real.log x) ^ A ≤ x ^ xi := by
  have hlim : Tendsto (fun x : ℝ => c * ((Real.log x) ^ A / x ^ xi))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop A hxi).tendsto_div_nhds_zero).const_mul c
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℝ)] with x hs hx
  have hs' : c * (Real.log x) ^ A / x ^ xi ≤ 1 := by
    simpa only [mul_div_assoc] using hs.le
  simpa only [one_mul] using
    (div_le_iff₀ (Real.rpow_pos_of_pos hx xi)).mp hs'

/-- A common logarithmic bound for the reciprocal-prime subsets. -/
theorem exists_eventually_prime_harmonic_le_logLog :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      P ⊆ primesUpTo ⌊x⌋₊ → (∑ p ∈ P, (p : ℝ)⁻¹) ≤ C * Real.log (Real.log x) := by
  obtain ⟨C, hC, hmertens⟩ := mertensSecond_eventually
  refine ⟨1 + |mertensSecondConstant| + C, by positivity, ?_⟩
  filter_upwards [hmertens, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with x hM hlog hloglog
  intro P hP
  have hsmall : C / Real.log x ≤ C := div_le_self hC.le hlog
  have hc : mertensSecondConstant ≤ |mertensSecondConstant| := le_abs_self _
  have htop := (abs_le.mp hM).2
  have hsubset : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ primeReciprocalSum ⌊x⌋₊ := by
    simp only [primeReciprocalSum, one_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg hP
    intro p _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg p)
  change 1 ≤ Real.log (Real.log x) at hloglog
  calc
    _ ≤ primeReciprocalSum ⌊x⌋₊ := hsubset
    _ ≤ Real.log (Real.log x) + |mertensSecondConstant| + C := by linarith
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hloglog (abs_nonneg mertensSecondConstant),
        mul_le_mul_of_nonneg_left hloglog hC.le]


end
end ImbalancedChen.Part3.BrunScalarBounds
