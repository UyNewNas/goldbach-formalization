import ReciprocalPairGcdGroupSum

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Normalize the actual common-modulus gcd bound in either ordering.
The absolute reduced difference is written as max minus min. -/
theorem reciprocal_actual_pair_zero_ratio_le
    (d n n' A : ℕ) (hd : 0 < d) (hn : 0 < n) (hn' : 0 < n') :
    let g := n.gcd n'
    let a := n/g
    let b := n'/g
    let L := (d*n).lcm (d*n')
    (L.gcd (A*(max a b-min a b)) : ℝ)/L ≤
      ((a.gcd A : ℝ)/a)*((b.gcd A : ℝ)/b) := by
  have hordered (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
      let g := u.gcd v
      let a := u/g
      let b := v/g
      let L := (d*u).lcm (d*v)
      (L.gcd (A*(b-a)) : ℝ)/L ≤
        ((a.gcd A : ℝ)/a)*((b.gcd A : ℝ)/b) := by
    let g := u.gcd v
    let a := u/g
    let b := v/g
    let L := (d*u).lcm (d*v)
    change (L.gcd (A*(b-a)) : ℝ)/L ≤
      ((a.gcd A : ℝ)/a)*((b.gcd A : ℝ)/b)
    obtain ⟨_,_,_,hL,hdiv⟩ := reciprocal_actual_pair_zero_gcd d u v A hu huv
    have hv : 0 < v := hu.trans_le huv
    have ha : 0 < a := Nat.div_gcd_pos_of_pos_left _ hu
    have hb : 0 < b := Nat.div_gcd_pos_of_pos_right _ hv
    have hk : 0 < d*g := Nat.mul_pos hd (Nat.gcd_pos_of_pos_left _ hu)
    have hnum : L.gcd (A*(b-a)) ≤ (d*g)*(a.gcd A * b.gcd A) :=
      Nat.le_of_dvd (Nat.mul_pos hk (Nat.mul_pos
        (Nat.gcd_pos_of_pos_left A ha) (Nat.gcd_pos_of_pos_left A hb))) hdiv
    have hden : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ (((d*g)*(a.gcd A * b.gcd A) : ℕ) : ℝ)/L :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hnum) hden
      _ = _ := by
        change L = (d*g)*(a*b) at hL
        rw [hL, Nat.cast_mul, Nat.cast_mul (d*g), ← div_mul_div_comm,
          div_self (ne_of_gt (Nat.cast_pos.mpr hk : (0 : ℝ) < ((d*g : ℕ) : ℝ))),
          one_mul, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
  let g := n.gcd n'
  let a := n/g
  let b := n'/g
  let L := (d*n).lcm (d*n')
  change (L.gcd (A*(max a b-min a b)) : ℝ)/L ≤
    ((a.gcd A : ℝ)/a)*((b.gcd A : ℝ)/b)
  by_cases h : n ≤ n'
  · have hab : a ≤ b := Nat.div_le_div_right h
    rw [max_eq_right hab, min_eq_left hab]
    exact hordered n n' hn h
  · have h' : n' ≤ n := Nat.le_of_not_ge h
    have hba : b ≤ a := Nat.div_le_div_right h'
    rw [max_eq_left hba, min_eq_right hba]
    have hs := hordered n' n hn' h'
    dsimp only at hs
    rw [Nat.gcd_comm n' n, Nat.lcm_comm (d*n') (d*n), mul_comm
      (((n'/g).gcd A : ℝ)/(n'/g : ℕ))] at hs
    exact hs

/-- Aggregate exactly the zero-frequency common modulus gcd ratio.
The diagonal is included only as a nonnegative majorant. -/
theorem reciprocal_actual_zero_gcd_sum_le (d A U : ℕ) (hd : 0 < d) :
    (∑ n ∈ Icc 1 U, ∑ n' ∈ Icc 1 U,
      let g := n.gcd n'
      let a := n/g
      let b := n'/g
      let L := (d*n).lcm (d*n')
      (L.gcd (A*(max a b-min a b)) : ℝ)/L) ≤
      (U : ℝ)*(∑ a ∈ Icc 1 U, (a.gcd A : ℝ)/a)^2 := by
  refine (sum_le_sum fun n hn => sum_le_sum fun n' hn' => ?_).trans
    (reciprocal_pair_gcd_group_sum_le A U)
  exact reciprocal_actual_pair_zero_ratio_le d n n' A hd
    (mem_Icc.mp hn).1 (mem_Icc.mp hn').1

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_actual_pair_zero_ratio_le
#print axioms ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_le
