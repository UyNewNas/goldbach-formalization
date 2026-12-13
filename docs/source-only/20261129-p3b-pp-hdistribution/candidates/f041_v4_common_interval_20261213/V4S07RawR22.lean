import V4S07UniformCJ

/-! F041.S07 / I41-R22: the raw binder in the fixed oldspace root is
the complete classical level sum, not the restricted levelEnergy field.
Expose exactly that raw type, with one uniform constant, from the
registered half-exponent Theorem J on the same family. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Finset
open scoped BigOperators NNReal
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly (phaseAt)

theorem v4_s07_raw_R22_of_half_exponent
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CJ : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hJhalf : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^(δ/2))*N*(N+Q)) :
    ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (v4_s07_enlargedCJ CJ δ * (Q*N)^δ)*N*(N+Q) := by
  intro N Q ω hN hQ
  have hN0 : 0 ≤ N := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have ht : (1/4:ℝ) ≤ Q*N := by
    have h := mul_le_mul hQ hN (by norm_num : 0 ≤ (1/2:ℝ)) hQ0
    norm_num at h
    exact h
  have hp := v4_s07_half_to_full_power ht hδ
  refine (hJhalf N Q ω hN hQ).trans ?_
  have hc := mul_le_mul_of_nonneg_left hp CJ.coe_nonneg
  have hc' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hN0) (add_nonneg hN0 hQ0)
  change (CJ:ℝ) * (Q*N)^(δ/2)*N*(N+Q) ≤
    ((CJ:ℝ)*(4:ℝ)^(δ/2)) * (Q*N)^δ*N*(N+Q)
  simpa only [mul_assoc] using hc'

#print axioms v4_s07_raw_R22_of_half_exponent
end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
