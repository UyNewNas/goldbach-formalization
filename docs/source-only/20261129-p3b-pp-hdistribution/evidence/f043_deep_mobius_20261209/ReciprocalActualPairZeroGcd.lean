import ReciprocalPairZeroGcd

namespace ImbalancedChen.Part3

/-- Bind the accepted zero-frequency divisor estimate to the actual
ordered long-variable pair and its common modulus. The original pair is
recoverable from its gcd and reduced factors, so this is also the
arithmetic input to the gcd-group sum reindex. -/
theorem reciprocal_actual_pair_zero_gcd
    (d n n' A : Nat) (hn : 0 < n) (hnn : n ≤ n') :
    let g := n.gcd n'
    let a := n/g
    let b := n'/g
    let L := (d*n).lcm (d*n')
    g*a = n ∧ g*b = n' ∧ a.gcd b = 1 ∧
      L = (d*g)*(a*b) ∧
      L.gcd (A*(b-a)) ∣ (d*g)*(a.gcd A * b.gcd A) := by
  let g := n.gcd n'
  let a := n/g
  let b := n'/g
  let L := (d*n).lcm (d*n')
  change g*a = n ∧ g*b = n' ∧ a.gcd b = 1 ∧
    L = (d*g)*(a*b) ∧
    L.gcd (A*(b-a)) ∣ (d*g)*(a.gcd A * b.gcd A)
  have ha : g*a = n := by
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n n')
  have hb : g*b = n' := by
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right n n')
  have hc : a.gcd b = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hn
  have hab : a ≤ b := Nat.div_le_div_right hnn
  have hla : n.lcm n' = n*b := by
    change n.lcm n' = n*(n'/n.gcd n')
    rw [← Nat.mul_div_assoc n (Nat.gcd_dvd_right n n'), Nat.lcm_eq_mul_div]
  have hL : L = (d*g)*(a*b) := by
    calc
      L = d*(n*b) := by
        change (d*n).lcm (d*n') = d*(n*b)
        rw [Nat.lcm_mul_left,hla]
      _ = (d*g)*(a*b) := by
        rw [← ha, Nat.mul_assoc g a b, Nat.mul_assoc d g (a*b)]
  refine ⟨ha,hb,hc,hL,?_⟩
  rw [hL]
  exact reciprocal_pair_zero_gcd_dvd (d*g) a b A hab hc

end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_actual_pair_zero_gcd
