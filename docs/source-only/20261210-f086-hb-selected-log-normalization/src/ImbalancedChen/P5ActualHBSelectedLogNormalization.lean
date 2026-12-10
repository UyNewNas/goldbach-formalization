import ImbalancedChen.P5ActualHBSelectedMediumRole

namespace ImbalancedChen.P5Z.ActualHBSelectedLogNormalization
noncomputable section
open Classical
open ActualRoughHeathBrownWords HBRightClosedDyadicRoles
open ActualHBMediumBranchPartition SmoothChartHBDyadicPartition
open ActualHBSelectedMediumRole
open ImbalancedChen.Part3

/-- The original logarithmic role of the actual selected retained HB
occurrence, with its positive external scalar kept exactly.
The profile is bounded only on the actual open-closed interval. -/
theorem selected_log_normalization
    {S : Finset ℕ} {N j i : ℕ} {psi : ℝ → ℂ} {R z y A B : ℝ}
    {w : ℕ → ℂ} {bs : List Block}
    (hret : bs ∈ retained S N psi R z y w j)
    (hA : 1 < A) (hsel : firstMedium A B bs = some i) :
    ∃ (hi : i < bs.length) (hr : i < (roles j).length) (k : ℕ),
      bs[i] = .dyadic k ∧ Medium A B bs[i] ∧
      0 < Real.log (((2^(k+1) : ℕ) : ℝ)) ∧
      (∀ p : ℕ, (2^k : ℕ) < p → p ≤ 2^(k+1) →
        ‖((Real.log (p : ℝ) / Real.log (((2^(k+1) : ℕ) : ℝ))) : ℂ)‖ ≤ 1) ∧
      ((roles j)[i] = .logarithm →
        ∀ p : ℕ, blockValue z y (roles j)[i] bs[i] p =
          (Real.log (((2^(k+1) : ℕ) : ℝ)) : ℂ) *
            (if (2^k : ℕ) < p ∧ p ≤ 2^(k+1)
             then ((Real.log (p : ℝ) / Real.log (((2^(k+1) : ℕ) : ℝ))) : ℂ) *
               roughOneSlot z p else 0)) := by
  obtain ⟨hi, hr, k, hk, hm, hcoeff⟩ := selected_medium_role_interval hret hA hsel
  have hpow : 1 < (2^(k+1) : ℕ) := by
    rw [pow_succ]
    have hp : 0 < (2^k : ℕ) := Nat.pow_pos (by decide)
    omega
  have hlog : 0 < Real.log (((2^(k+1) : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast hpow)
  refine ⟨hi, hr, k, hk, hm, hlog, ?_, ?_⟩
  · intro p hlo hhi
    have hp : 1 ≤ p := by
      have hpos : 0 < (2^k : ℕ) := Nat.pow_pos (by decide)
      omega
    have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
    have hle : Real.log (p : ℝ) ≤ Real.log (((2^(k+1) : ℕ) : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hhi)
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hl, abs_of_pos hlog]
    exact (div_le_iff₀ hlog).2 (by simpa only [one_mul] using hle)
  · intro hrole p
    rw [hcoeff p, hrole]
    by_cases hI : (2^k : ℕ) < p ∧ p ≤ 2^(k+1)
    · simp only [if_pos hI, roughLog, ← mul_assoc]
      have hne : (Real.log (((2^(k+1) : ℕ) : ℝ)) : ℂ) ≠ 0 := by
        exact_mod_cast hlog.ne'
      rw [mul_div_cancel₀ _ hne]
    · simp only [if_neg hI, mul_zero]

end
end ImbalancedChen.P5Z.ActualHBSelectedLogNormalization
