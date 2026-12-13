import V4S07StandardField

/-! F041.S07 / I41-R22 and I41-P58: one half-exponent classical input
suffices for the exact standard-window field after a uniform constant
enlargement. The physical DFT proof keeps the half-exponent input itself.
Candidate, awaiting strict compilation and kernel replay. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Finset
open scoped BigOperators NNReal
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly (phaseAt)

/-- Since N,Q≥1/2, their product can be less than one. Preserve this
endpoint in the change from delta/2 to delta. -/
theorem v4_s07_half_to_full_power {t δ : ℝ}
    (ht : 1/4 ≤ t) (hδ : 0 ≤ δ) :
    t^(δ/2) ≤ (4:ℝ)^(δ/2) * t^δ := by
  have ht0 : 0 < t := by linarith
  have h4t : (1:ℝ) ≤ 4*t := by linarith
  have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ)) h4t
    (show 0 ≤ δ/2 by positivity)
  rw [Real.one_rpow, Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) ht0.le] at h
  calc
    _ = 1*t^(δ/2) := by ring
    _ ≤ ((4:ℝ)^(δ/2)*t^(δ/2))*t^(δ/2) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht0.le _)
    _ = (4:ℝ)^(δ/2)*t^δ := by
      rw [mul_assoc, ← Real.rpow_add ht0]
      congr 1
      ring

/-- Fix the enlarged CJ before quantifying over levels, coefficients or
phase. It is a constant for the same spectral family. -/
def v4_s07_enlargedCJ (CJ : ℝ≥0) (δ : ℝ) : ℝ≥0 :=
  ⟨(CJ:ℝ)*(4:ℝ)^(δ/2), by positivity⟩

theorem v4_s07_standard_field_of_half_exponent
    {E : ℕ+ → Type} [∀ z, Fintype (E z)]
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (CJ : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hJhalf : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^(δ/2))*N*(N+Q)) :
    ∀ (levels : Finset ℕ+) (J : Finset ℕ) (N Q ω : ℝ),
      1/2 ≤ N → 1/2 ≤ Q →
      (∀ m : ℕ, m ∈ J ↔ (m : ℝ) ∈ Set.Ioc N (2*N)) →
      levelEnergy J ω (threshold N Q)
        (fun v : ExceptionalOn E levels => tau (lambda v.1.val v.2))
        (fun v n => RE v.1.val false v.2 (n : ℤ)) (fun v => v.1.val.val) Q
          ≤ (v4_s07_enlargedCJ CJ δ * (Q*N)^δ)*N*(N+Q) := by
  apply v4_s07_standard_field lambda RE (v4_s07_enlargedCJ CJ δ) δ
  intro N Q ω hN hQ
  have hN0 : 0 ≤ N := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have ht : (1/4:ℝ) ≤ Q*N := by
    have h := mul_le_mul hQ hN (by norm_num : 0 ≤ (1/2:ℝ)) hQ0
    norm_num at h
    exact h
  have hp := v4_s07_half_to_full_power ht hδ
  refine (hJhalf N Q ω hN hQ).trans ?_
  have hC := mul_le_mul_of_nonneg_left hp CJ.coe_nonneg
  have hCN := mul_le_mul_of_nonneg_right hC hN0
  have hCNQ := mul_le_mul_of_nonneg_right hCN (add_nonneg hN0 hQ0)
  change (CJ:ℝ) * (Q*N)^(δ/2)*N*(N+Q) ≤
    ((CJ:ℝ)*(4:ℝ)^(δ/2)) * (Q*N)^δ*N*(N+Q)
  simpa only [mul_assoc] using hCNQ

#print axioms v4_s07_half_to_full_power
#print axioms v4_s07_standard_field_of_half_exponent
end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
