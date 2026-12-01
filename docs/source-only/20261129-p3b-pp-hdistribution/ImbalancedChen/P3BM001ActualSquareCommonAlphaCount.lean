import ImbalancedChen.P3BM001ActualSquare

/-!
# The other alpha label in the physical common-alpha rejection

A common prime p gives a single class modulo the product of the common
modulus and p. The cover by prime-divisor witnesses stays on the original
alpha carrier. The cardinal bound counts each witness at most once.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

private theorem square_common_alpha_class_card_le (a : MediumAtom) (q n : ℕ)
    (hU : 1 ≤ a.U) (hq : 0 < q) :
    ((a.alphaCarrier.filter (fun m => Nat.ModEq q n m)).card : ℝ) ≤
      2 * a.U / (q : ℝ) + 1 := by
  let F := a.alphaCarrier.filter (fun m => Nat.ModEq q n m)
  let M := Nat.floor (2 * a.U)
  have hcard : F.card ≤ M / q + 1 := by
    rw [← card_range (M / q + 1)]
    apply card_le_card_of_injOn (fun v : ℕ => v / q)
    · intro v hv
      have hle : v ≤ M := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hv).1).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
    · intro v hv w hw he
      have hv' : v % q = n % q := (mem_filter.mp hv).2.symm
      have hw' : w % q = n % q := (mem_filter.mp hw).2.symm
      change v / q = w / q at he
      calc
        v = v % q + q * (v / q) := (Nat.mod_add_div v q).symm
        _ = w % q + q * (w / q) := by rw [hv', hw', he]
        _ = w := Nat.mod_add_div w q
  have hMF : (M : ℝ) ≤ 2 * a.U := Nat.floor_le (by linarith)
  change (F.card : ℝ) ≤ _
  calc
    _ ≤ ((M / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ (M : ℝ) / (q : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hMF (Nat.cast_pos.mpr hq).le) le_rfl

/-- The number of literal alpha labels in the common-modulus class which
share a prime larger than z with the fixed primitive alpha label. -/
theorem squareCommonAlpha_count_le (a : MediumAtom) (ell n₁ : ℕ) {z : ℝ}
    (hU : 1 ≤ a.U) (hell : 0 < ell) (hn₁ : n₁ ∈ a.alphaCarrier)
    (hcop : n₁.Coprime ell) (hz : 0 < z) :
    ((a.alphaCarrier.filter (fun n₂ => Nat.ModEq ell n₁ n₂ ∧
        ∃ p : ℕ, p.Prime ∧ z < (p : ℝ) ∧ p ∣ n₁ ∧ p ∣ n₂)).card : ℝ) ≤
      (n₁.divisors.card : ℝ) * (2 * a.U / ((ell : ℝ) * z) + 1) := by
  let P := n₁.primeFactors.filter (fun p : ℕ => z < (p : ℝ))
  let C (p : ℕ) := a.alphaCarrier.filter (fun n₂ => Nat.ModEq (ell * p) n₁ n₂)
  let N := a.alphaCarrier.filter (fun n₂ => Nat.ModEq ell n₁ n₂ ∧
    ∃ p : ℕ, p.Prime ∧ z < (p : ℝ) ∧ p ∣ n₁ ∧ p ∣ n₂)
  have hlow : a.U ≤ (n₁ : ℝ) :=
    (Nat.le_ceil a.U).trans (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn₁).1).1)
  have hnpos : 0 < n₁ := by
    exact_mod_cast (show (0 : ℝ) < n₁ from zero_lt_one.trans_le (hU.trans hlow))
  have hcover : N ⊆ P.biUnion C := by
    intro n₂ hn₂
    obtain ⟨hcarrier, hclass, p, hp, hpz, hp₁, hp₂⟩ := mem_filter.mp hn₂
    have hcp : p.Coprime ell := hcop.of_dvd_left hp₁
    have hpclass : Nat.ModEq p n₁ n₂ :=
      hp₁.modEq_zero_nat.trans hp₂.modEq_zero_nat.symm
    have hprod : Nat.ModEq (ell * p) n₁ n₂ := by
      have h := Nat.mod_lcm hclass hpclass
      rwa [hcp.symm.lcm_eq_mul] at h
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hp₁, hnpos.ne'⟩, hpz⟩,
      mem_filter.mpr ⟨hcarrier, hprod⟩⟩
  have hcard : N.card ≤ ∑ p ∈ P, (C p).card :=
    (card_le_card hcover).trans card_biUnion_le
  have hP : (P.card : ℝ) ≤ (n₁.divisors.card : ℝ) := by
    have hsub : P ⊆ n₁.divisors := by
      unfold P
      rw [Nat.primeFactors_eq_to_filter_divisors_prime]
      exact (filter_subset _ _).trans (filter_subset _ _)
    exact_mod_cast card_le_card hsub
  let K := 2 * a.U / ((ell : ℝ) * z) + 1
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have h2U : 0 ≤ 2 * a.U := by linarith
  have hK : 0 ≤ K := add_nonneg (div_nonneg h2U (mul_nonneg hellR.le hz.le)) zero_le_one
  change (N.card : ℝ) ≤ (n₁.divisors.card : ℝ) * K
  calc
    _ ≤ ∑ p ∈ P, ((C p).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _p ∈ P, K := by
      apply sum_le_sum
      intro p hp
      have hp' := mem_filter.mp hp
      have hpPos := (Nat.mem_primeFactors.mp hp'.1).1.pos
      refine (square_common_alpha_class_card_le a (ell * p) n₁ hU
        (Nat.mul_pos hell hpPos)).trans ?_
      change 2 * a.U / ((ell * p : ℕ) : ℝ) + 1 ≤ 2 * a.U / ((ell : ℝ) * z) + 1
      rw [Nat.cast_mul]
      exact add_le_add (div_le_div_of_nonneg_left h2U (mul_pos hellR hz)
        (mul_le_mul_of_nonneg_left hp'.2.le hellR.le)) le_rfl
    _ = (P.card : ℝ) * K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hP hK

end
end ImbalancedChen.Part3.M001
