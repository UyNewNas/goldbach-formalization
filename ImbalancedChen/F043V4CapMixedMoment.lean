import ImbalancedChen.Part3ProperPowerResidualPayment

/-! F043.9.rev1: finite mixed moment on the original complete-product
carrier. No shifted divisor estimate is assumed beyond the ordinary
positive-integer divisor moments supplied in the subsequent consumer.
The exact product N is excluded before taking a distance. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

/-- A shift has at most two preimages, proved by the two disjoint
sides of the original target. -/
theorem distanceMoment_le_twice (B : Finset ℕ) (N X : ℕ)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hB : ∀ b ∈ B, b ≠ N ∧ Nat.dist b N ≤ X) :
    (∑ b ∈ B, f (Nat.dist b N)) ≤ 2 * ∑ n ∈ Icc 1 X, f n := by
  let L := B.filter (fun b => b < N)
  let R := B.filter (fun b => N < b)
  have hsplit : (∑ b ∈ B, f (Nat.dist b N)) =
      (∑ b ∈ L, f (Nat.dist b N)) + ∑ b ∈ R, f (Nat.dist b N) := by
    dsimp [L,R]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rcases lt_or_gt_of_ne (hB b hb).1 with h | h
    · simp [h, not_lt_of_ge h.le]
    · simp [h, not_lt_of_ge h.le]
  have hbound (S : Finset ℕ) (hS : S ⊆ B)
      (hinj : Set.InjOn (fun b => Nat.dist b N) ↑S) :
      (∑ b ∈ S, f (Nat.dist b N)) ≤ ∑ n ∈ Icc 1 X, f n := by
    rw [← Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr
        ⟨Nat.dist_pos_of_ne (hB b (hS hb)).1, (hB b (hS hb)).2⟩
    · exact fun n _ _ => hf n
  have hL : Set.InjOn (fun b => Nat.dist b N) ↑L := by
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    change Nat.dist a N = Nat.dist b N at he
    rw [Nat.dist_eq_sub_of_le ha'.le, Nat.dist_eq_sub_of_le hb'.le] at he
    omega
  have hR : Set.InjOn (fun b => Nat.dist b N) ↑R := by
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    change Nat.dist a N = Nat.dist b N at he
    rw [Nat.dist_eq_sub_of_le_right ha'.le, Nat.dist_eq_sub_of_le_right hb'.le] at he
    omega
  rw [hsplit, two_mul]
  exact add_le_add (hbound L (Finset.filter_subset _ _) hL)
    (hbound R (Finset.filter_subset _ _) hR)

/-- Elementary separation of the fixed mixed moment. Both moment orders
are fixed before choosing the original-slot smoothing width. -/
theorem mixedMoment_le_ordinary (B : Finset ℕ) (N X r s : ℕ)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ X ∧ b ≠ N ∧ Nat.dist b N ≤ X) :
    (∑ b ∈ B, (b.divisors.card : ℝ)^r *
      ((Nat.dist b N).divisors.card : ℝ)^s) ≤
      ((∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^(2*r)) +
        2 * ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^(2*s)) / 2 := by
  have hfirst :
      (∑ b ∈ B, (b.divisors.card : ℝ)^(2*r)) ≤
        ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^(2*r) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb => Finset.mem_Icc.mpr ⟨(hB b hb).1,(hB b hb).2.1⟩)
      (fun _ _ _ => by positivity)
  have hsecond := distanceMoment_le_twice B N X
    (fun n => (n.divisors.card : ℝ)^(2*s)) (fun _ => by positivity)
    (fun b hb => (hB b hb).2.2)
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  calc
    _ ≤ (∑ b ∈ B, (b.divisors.card : ℝ)^(2*r)) +
        ∑ b ∈ B, ((Nat.dist b N).divisors.card : ℝ)^(2*s) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro b _
      rw [show 2*r = r*2 by omega, show 2*s = s*2 by omega,
        pow_mul, pow_mul]
      nlinarith [sq_nonneg ((b.divisors.card : ℝ)^r -
          ((Nat.dist b N).divisors.card : ℝ)^s)]
    _ ≤ _ := add_le_add hfirst hsecond

/-- Actual labelled integer fibres pay the multiplicity of a complete
product, not the number of distinct products. -/
theorem labelledMoment_le_productMoment (k P : ℕ)
    (T : Finset (Fin k → Fin (P + 1))) (B : Finset ℕ)
    (hB : ∀ t ∈ T, labelledProduct t ∈ B)
    (hpos : ∀ b ∈ B, b ≠ 0) (F : ℕ → ℝ) (hF : ∀ b, 0 ≤ F b) :
    (∑ t ∈ T, F (labelledProduct t)) ≤
      ∑ b ∈ B, (b.divisors.card : ℝ)^k * F b := by
  rw [← Finset.sum_fiberwise_of_maps_to hB (fun t => F (labelledProduct t))]
  apply Finset.sum_le_sum
  intro b hb
  have hcard : (T.filter (fun t => labelledProduct t = b)).card ≤
      b.divisors.card ^ k := by
    apply le_trans (Finset.card_le_card (show T.filter (fun t => labelledProduct t = b) ⊆
        (Finset.univ : Finset (Fin k → Fin (P + 1))).filter
          (fun t => labelledProduct t = b) from by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩))
    exact card_labelledProduct_fibre_le k P b (hpos b hb)
  calc
    _ = ∑ t ∈ T.filter (fun t => labelledProduct t = b), F b := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    _ = ((T.filter (fun t => labelledProduct t = b)).card : ℝ) * F b := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hF b)

#print axioms distanceMoment_le_twice
#print axioms mixedMoment_le_ordinary
#print axioms labelledMoment_le_productMoment
end
end ImbalancedChen.Part3.F043V4
