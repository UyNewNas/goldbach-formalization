import ReciprocalGcdHarmonicFinite
import Mathlib.NumberTheory.Harmonic.Bounds

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Consume the checked finite zero-frequency sum with the pinned
harmonic logarithmic bound, without the Fourier completion import. -/
theorem reciprocal_actual_zero_gcd_sum_log_le (d A U : ℕ)
    (hd : 0 < d) (hA : 0 < A) :
    (∑ n ∈ Icc 1 U, ∑ n' ∈ Icc 1 U,
      let g := n.gcd n'
      let a := n/g
      let b := n'/g
      let L := (d*n).lcm (d*n')
      (L.gcd (A*(max a b-min a b)) : ℝ)/L) ≤
      (U : ℝ)*((A.divisors.card : ℝ)*(1+Real.log U))^2 := by
  have hcast : (∑ a ∈ Icc 1 U, (1 : ℝ)/a) = (harmonic U : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, one_div]
  have hh : (∑ a ∈ Icc 1 U, (1 : ℝ)/a) ≤ 1+Real.log U := by
    rw [hcast]
    exact harmonic_le_one_add_log U
  have hmul := mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg A.divisors.card : (0 : ℝ) ≤ A.divisors.card)
  have hpos : 0 ≤ (A.divisors.card : ℝ)*(∑ a ∈ Icc 1 U, (1 : ℝ)/a) :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ =>
      div_nonneg zero_le_one (Nat.cast_nonneg _)))
  refine (reciprocal_actual_zero_gcd_sum_harmonic_le d A U hd hA).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [pow_two,pow_two]
  exact mul_le_mul hmul hmul hpos (hpos.trans hmul)

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_log_le
