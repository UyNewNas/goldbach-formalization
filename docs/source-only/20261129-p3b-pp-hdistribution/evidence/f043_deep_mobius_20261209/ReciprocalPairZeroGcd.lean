import Init

namespace ImbalancedChen.Part3

/-- Exact divisor domination for the zero completion frequency of the
non-diagonal modulus reciprocal pair. The ordered reduced factors satisfy
a <= b; the opposite ordering uses the same bound after swapping them.
All arithmetic is in Init, without real/complex or Mathlib imports. -/
theorem reciprocal_pair_zero_gcd_dvd
    (k a b A : Nat) (hab : a ≤ b) (hc : a.gcd b = 1) :
    (k*(a*b)).gcd (A*(b-a)) ∣ k*(a.gcd A * b.gcd A) := by
  have ha : a.gcd (b-a) = 1 :=
    (Nat.gcd_sub_self_right hab).trans hc
  have hb : b.gcd (b-a) = 1 := by
    rw [Nat.gcd_self_sub_right hab, Nat.gcd_comm b a, hc]
  have hga : a.gcd (A*(b-a)) = a.gcd A :=
    Nat.gcd_mul_left_right_of_gcd_eq_one ha
  have hgb : b.gcd (A*(b-a)) = b.gcd A :=
    Nat.gcd_mul_left_right_of_gcd_eq_one hb
  have hscale : (k*(a*b)).gcd (A*(b-a)) ∣
      k*((a*b).gcd (A*(b-a))) := by
    have h := Nat.gcd_dvd_gcd_mul_left_right (k*(a*b)) (A*(b-a)) k
    rwa [Nat.gcd_mul_left] at h
  have hprod : (a*b).gcd (A*(b-a)) ∣ a.gcd A * b.gcd A := by
    have h := Nat.gcd_mul_left_dvd_mul_gcd (A*(b-a)) a b
    rwa [hga,hgb] at h
  exact Nat.dvd_trans hscale (Nat.mul_dvd_mul_left k hprod)

end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_pair_zero_gcd_dvd
