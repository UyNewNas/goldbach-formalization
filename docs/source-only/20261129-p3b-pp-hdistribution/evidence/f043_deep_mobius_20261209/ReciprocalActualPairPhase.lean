import ReciprocalPairPhase
import Mathlib.Data.Int.GCD

namespace ImbalancedChen.Part3

/-- Actual long-variable pair at the nonzero signed frequency.
The common denominator and Bezout witnesses are fixed by the original
integer variables, not supplied as new hypotheses. -/
theorem reciprocal_actual_pair_phase
    (q d n n' N : ℕ) [NeZero q] (k : ℤ)
    (hd : 0 < d) (hn : 0 < n) (hn' : 0 < n')
    (hB : (d*n).Coprime q) (hB' : (d*n').Coprime q) :
    let g := n.gcd n'
    let a := n/g
    let b := n'/g
    let L := (d*n).lcm (d*n')
    let C := (N : ℤ)*k*((b : ℤ)-(a : ℤ))
    ZMod.stdAddChar ((((N : ℤ)*k : ℤ) : ZMod q) *
      (((d*n : ℕ) : ZMod q)⁻¹ - ((d*n' : ℕ) : ZMod q)⁻¹)) =
      @ZMod.stdAddChar L ⟨Nat.lcm_ne_zero (Nat.mul_ne_zero hd.ne' hn.ne')
        (Nat.mul_ne_zero hd.ne' hn'.ne')⟩ (((-C : ℤ) : ZMod L) * (q : ZMod L)⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ))) := by
  let g := n.gcd n'
  let a := n/g
  let b := n'/g
  let L := (d*n).lcm (d*n')
  have : NeZero L := ⟨Nat.lcm_ne_zero (Nat.mul_ne_zero hd.ne' hn.ne')
    (Nat.mul_ne_zero hd.ne' hn'.ne')⟩
  have hqL : q.Coprime L :=
    (hB.symm.mul_right hB'.symm).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
  have hleft : (d*n)*b = L := by
    change (d*n)*(n'/n.gcd n') = (d*n).lcm (d*n')
    rw [Nat.lcm_mul_left, Nat.lcm_eq_mul_div,
      Nat.mul_div_assoc n (Nat.gcd_dvd_right n n'), Nat.mul_assoc]
  have hright : (d*n')*a = L := by
    change (d*n')*(n/n.gcd n') = (d*n).lcm (d*n')
    rw [Nat.lcm_comm (d*n) (d*n'), Nat.lcm_mul_left, Nat.lcm_eq_mul_div,
      Nat.gcd_comm n' n, Nat.mul_div_assoc n' (Nat.gcd_dvd_left n n'), Nat.mul_assoc]
  have ht : (q : ℤ)*q.gcdA L = 1+(L : ℤ)*(-q.gcdB L) := by
    have h := Nat.gcd_eq_gcd_ab q L
    rw [hqL.gcd_eq_one] at h
    calc
      _ = ((q : ℤ)*q.gcdA L + (L : ℤ)*q.gcdB L) +
          (L : ℤ)*(-q.gcdB L) := by ring
      _ = _ := by rw [← h, Nat.cast_one]
  have hx : ((d*n : ℕ) : ℤ)*(b : ℤ) = L := by exact_mod_cast hleft
  have hy : ((d*n' : ℕ) : ℤ)*(a : ℤ) = L := by exact_mod_cast hright
  exact reciprocal_pair_common_denominator_phase q L (d*n) (d*n')
    (q.gcdA L) (-q.gcdB L) b a ((N : ℤ)*k) hqL hB hB' ht hx hy

end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_actual_pair_phase
