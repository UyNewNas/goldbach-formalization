import ImbalancedChen.P3BSharpTwoLongCompletion
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators
open private divisorMultiple_harmonic divisorWeight
  from ImbalancedChen.P3BSharpTwoLongCompletion

/-- Actual zero-frequency pair budget, using the already available
divisor-multiple harmonic bound. The frequency numerator A=|Nk|
dominates the reduced long variable bound H in the locked row. -/
theorem reciprocal_pair_gcd_harmonic_le (A H : ℕ) (hA : 0 < A)
    (hH : H < A) :
    (∑ a ∈ Icc 1 H, (a.gcd A : ℝ)/(a : ℝ)) ≤
      (A.divisors.card : ℝ) * (2*(1+Real.log A)) := by
  classical
  have hpoint (a : ℕ) (ha : a ∈ Icc 1 H) :
      (a.gcd A : ℝ)/(a : ℝ) ≤
        ∑ d ∈ A.divisors, if d ∣ a then (d : ℝ)/a else 0 := by
    have hg : a.gcd A ∈ A.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hA.ne'⟩
    simpa only [if_pos (Nat.gcd_dvd_left a A)] using
      (single_le_sum (f := fun d : ℕ => if d ∣ a then (d : ℝ)/a else 0)
        (fun d _ => by split_ifs <;> positivity) hg)
  have hdBound (d : ℕ) (hd : d ∈ A.divisors) :
      (∑ a ∈ (Icc 1 H).filter (fun a => d ∣ a), (d : ℝ)/a) ≤
        2*(1+Real.log A) := by
    have hsub : (Icc 1 H).filter (fun a => d ∣ a) ⊆
        (Icc 1 (A-1)).filter (fun a => d ∣ a) := by
      intro a ha
      obtain ⟨haI,had⟩ := mem_filter.mp ha
      obtain ⟨ha1,haH⟩ := mem_Icc.mp haI
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1,by omega⟩,had⟩
    calc
      _ ≤ ∑ a ∈ (Icc 1 (A-1)).filter (fun a => d ∣ a), (d : ℝ)/a :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ a ∈ (Icc 1 (A-1)).filter (fun a => d ∣ a),
            (d : ℝ)/((min a (A-a) : ℕ) : ℝ) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨ha1,haA⟩ := mem_Icc.mp (mem_filter.mp ha).1
        have hp : 0 < min a (A-a) := by omega
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (by exact_mod_cast hp) (by exact_mod_cast min_le_left a (A-a))
      _ ≤ _ := divisorMultiple_harmonic A d hA (Nat.pos_of_mem_divisors hd)
        (Nat.dvd_of_mem_divisors hd)
  calc
    _ ≤ ∑ a ∈ Icc 1 H, ∑ d ∈ A.divisors,
        if d ∣ a then (d : ℝ)/a else 0 := sum_le_sum hpoint
    _ = ∑ d ∈ A.divisors, ∑ a ∈ (Icc 1 H).filter (fun a => d ∣ a),
        (d : ℝ)/a := by
      rw [sum_comm]
      exact sum_congr rfl (fun d _ => (sum_filter _ _).symm)
    _ ≤ ∑ _d ∈ A.divisors, 2*(1+Real.log A) := sum_le_sum hdBound
    _ = _ := by simp only [sum_const,nsmul_eq_mul]

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_pair_gcd_harmonic_le
