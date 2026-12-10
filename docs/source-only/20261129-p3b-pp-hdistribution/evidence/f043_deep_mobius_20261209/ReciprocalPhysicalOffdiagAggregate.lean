import ReciprocalPhysicalPairBound
import ReciprocalSignedZeroGcdLogBudget

namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Sum the actual physical off-diagonal pair bounds on the retained
interval. V and B are the two remaining uniform physical scale budgets. -/
theorem reciprocalPhysicalPair_offdiag_sum_le
    (d N U l u : ℕ) (k : ℤ) (I : Finset ℕ) (V B : ℝ)
    (hd : 0 < d) (hN : 0 < N) (hk : k ≠ 0) (hlu : l < u)
    (hI : I ⊆ Icc 1 U) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hvar : ∀ n ∈ I, ∀ n' ∈ I, n ≠ n' →
      let g := n.gcd n'
      let L := (d*n).lcm (d*n')
      let C := (N : ℤ)*k*(((n'/g : ℕ) : ℤ)-((n/g : ℕ) : ℤ))
      1 + (2*Real.pi * |(C : ℝ)| / (L : ℝ))/(l+1 : ℕ) ≤ V)
    (hcost : ∀ n ∈ I, ∀ n' ∈ I, n ≠ n' →
      let L := (d*n).lcm (d*n')
      2 * (L.divisors.card : ℝ)^2 * Real.sqrt L * (1 + Real.log L) ≤ B) :
    (∑ n ∈ I, ∑ n' ∈ I.erase n,
      ‖∑ q ∈ Ioc l u, reciprocalPhysicalPair q d n n' N k‖) ≤
      V * ((I.card : ℝ)^2 * B + (u-l : ℕ) *
        ((U : ℝ)*(((N*k.natAbs).divisors.card : ℝ)*(1+Real.log U))^2)) := by
  let Z (n n' : ℕ) : ℝ :=
    let g := n.gcd n'
    let L := (d*n).lcm (d*n')
    let C := (N : ℤ)*k*((((n'/g : ℕ) : ℤ))-((n/g : ℕ) : ℤ))
    (L.gcd C.natAbs : ℝ)/L
  have hZ (n n' : ℕ) : 0 ≤ Z n n' := by dsimp [Z]; positivity
  have hzsum : (∑ n ∈ I, ∑ n' ∈ I.erase n, Z n n') ≤
      (U : ℝ)*(((N*k.natAbs).divisors.card : ℝ)*(1+Real.log U))^2 := by
    calc
      _ ≤ ∑ n ∈ I, ∑ n' ∈ Icc 1 U, Z n n' := by
        apply sum_le_sum
        intro n _
        exact sum_le_sum_of_subset_of_nonneg
          (fun n' hn' => hI (mem_erase.mp hn').2) (fun n' _ _ => hZ n n')
      _ ≤ ∑ n ∈ Icc 1 U, ∑ n' ∈ Icc 1 U, Z n n' :=
        sum_le_sum_of_subset_of_nonneg hI (fun n _ _ => sum_nonneg fun n' _ => hZ n n')
      _ ≤ _ := reciprocal_actual_signed_zero_gcd_sum_log_le d N U k hd hN hk
  have hcount : (∑ n ∈ I, ∑ _n' ∈ I.erase n, B) ≤ (I.card : ℝ)^2 * B := by
    calc
      _ ≤ ∑ _n ∈ I, ∑ _n' ∈ I, B := by
        apply sum_le_sum
        intro n _
        exact sum_le_sum_of_subset_of_nonneg (erase_subset n I) (fun _ _ _ => hB)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  calc
    _ ≤ ∑ n ∈ I, ∑ n' ∈ I.erase n, V * (B + (u-l : ℕ) * Z n n') := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro n' hn'
      have hn'I := (mem_erase.mp hn').2
      have hne : n ≠ n' := Ne.symm (mem_erase.mp hn').1
      have hp : 0 < n := (mem_Icc.mp (hI hn)).1
      have hp' : 0 < n' := (mem_Icc.mp (hI hn'I)).1
      have h := norm_reciprocalPhysicalPair_Ioc_le d n n' N l u k hd hp hp' hne hlu
      refine h.trans ?_
      dsimp only at hvar hcost ⊢
      have hv := hvar n hn n' hn'I hne
      have hb := hcost n hn n' hn'I hne
      let L := (d*n).lcm (d*n')
      let C := (N : ℤ)*k*(((n'/n.gcd n' : ℕ) : ℤ)-((n/n.gcd n' : ℕ) : ℤ))
      change (1 + (2*Real.pi * |(C : ℝ)| / (L : ℝ))/(l+1 : ℕ)) *
        (2 * (L.divisors.card : ℝ)^2 * Real.sqrt L * (1 + Real.log L) +
          (((u-l : ℕ) : ℝ)/L) * (L.gcd C.natAbs : ℝ)) ≤ _
      have hzero : (((u-l : ℕ) : ℝ)/L) * (L.gcd C.natAbs : ℝ) =
          ((u-l : ℕ) : ℝ) * Z n n' := by dsimp [Z,L,C]; ring
      rw [hzero]
      exact mul_le_mul hv (add_le_add hb le_rfl) (by positivity) hV
    _ = V * ((∑ n ∈ I, ∑ _n' ∈ I.erase n, B) +
          (u-l : ℕ) * ∑ n ∈ I, ∑ n' ∈ I.erase n, Z n n') := by
      simp only [mul_sum, sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add hcount (mul_le_mul_of_nonneg_left hzsum (Nat.cast_nonneg _))) hV

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocalPhysicalPair_offdiag_sum_le
