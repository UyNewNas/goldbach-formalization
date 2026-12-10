import ReciprocalGcdHarmonicFinite

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Actual signed nonzero Fourier frequency, with both orderings of the
long-variable pair. This is the numerator of the ordinary reciprocal
completion's zero mode, not a replacement positive frequency. -/
theorem reciprocal_actual_signed_zero_gcd_sum_le
    (d N U : ℕ) (k : ℤ) (hd : 0 < d) (hN : 0 < N) (hk : k ≠ 0) :
    (∑ n ∈ Icc 1 U, ∑ n' ∈ Icc 1 U,
      let g := n.gcd n'
      let a := n/g
      let b := n'/g
      let L := (d*n).lcm (d*n')
      let C := (N : ℤ)*k*((b : ℤ)-(a : ℤ))
      (L.gcd C.natAbs : ℝ)/L) ≤
      (U : ℝ)*(((N*k.natAbs).divisors.card : ℝ)*
        (∑ a ∈ Icc 1 U, (1 : ℝ)/a))^2 := by
  have habs (a b : ℕ) :
      ((N : ℤ)*k*((b : ℤ)-(a : ℤ))).natAbs =
        (N*k.natAbs)*(max a b-min a b) := by
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    congr 1
    by_cases h : a ≤ b
    · rw [← Int.ofNat_sub h, Int.natAbs_natCast,
        max_eq_right h, min_eq_left h]
    · have h' : b ≤ a := Nat.le_of_not_ge h
      have hs : (b : ℤ)-(a : ℤ) = -((a : ℤ)-(b : ℤ)) := by omega
      rw [hs, Int.natAbs_neg, ← Int.ofNat_sub h', Int.natAbs_natCast,
        max_eq_left h', min_eq_right h']
  have hA : 0 < N*k.natAbs :=
    Nat.mul_pos hN (Nat.pos_of_ne_zero (fun h => hk (Int.natAbs_eq_zero.mp h)))
  simpa only [habs] using
    (reciprocal_actual_zero_gcd_sum_harmonic_le d (N*k.natAbs) U hd hA)

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_actual_signed_zero_gcd_sum_le
