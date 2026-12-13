import ImbalancedChen.P5ZU1011V4NonunitDictionary

/-! F086 V4: bounded rank with all repeated prime factors retained. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

private theorem list_product_floor (a : ℝ) (ha : 0 ≤ a) (l : List ℕ)
    (h : ∀ p ∈ l, a ≤ (p : ℝ)) :
    a ^ l.length ≤ (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have hl : ∀ q ∈ l, a ≤ (q : ℝ) := fun q hq => h q (by simp [hq])
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ]
    calc
      a ^ l.length * a ≤ (l.prod : ℝ) * (p : ℝ) :=
        mul_le_mul (ih hl) hp ha (Nat.cast_nonneg _)
      _ = _ := mul_comm _ _

theorem joint_rough_nonunit_rank {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : Label} (ht : t ∈ jointSelector N E) {q : ℕ}
    (hq1 : 1 < q) (hprod : multiplier t * q < N)
    (hrough : ChenPrimeRough (t.1.2 : ℝ) q) :
    1 ≤ q.primeFactorsList.length ∧ q.primeFactorsList.length ≤ 7 := by
  obtain ⟨_, _, _, _, h12, h23, h34⟩ := joint_carrier_order ht
  have hmin := (joint_band_and_mask ht).1
  let a : ℝ := (N : ℝ) ^ (417 / 5000 : ℝ)
  have hNreal : (1 : ℝ) < N := by exact_mod_cast hN
  have ha : 1 ≤ a := Real.one_le_rpow hNreal.le (by norm_num)
  have hp1 : a ≤ (t.1.1 : ℝ) := hmin
  have hp2 : a ≤ (t.1.2 : ℝ) := hp1.trans (by exact_mod_cast h12.le)
  have hp3 : a ≤ (t.2.1 : ℝ) := hp2.trans (by exact_mod_cast h23.le)
  have hp4 : a ≤ (t.2.2 : ℝ) := hp3.trans (by exact_mod_cast h34.le)
  have hqfloor : ∀ p ∈ q.primeFactorsList, a ≤ (p : ℝ) := by
    intro p hp
    exact hp2.trans (hrough p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp))
  have hqne : q ≠ 0 := by omega
  have hqp := Nat.prod_primeFactorsList hqne
  constructor
  · by_contra! h
    have hl : q.primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hl] at hqp
    simp at hqp
    omega
  · by_contra! h
    let l := t.1.1 :: t.1.2 :: t.2.1 :: t.2.2 :: q.primeFactorsList
    have hlfloor : ∀ p ∈ l, a ≤ (p : ℝ) := by
      intro p hp
      simp only [l, List.mem_cons] at hp
      rcases hp with h1 | h2 | h3 | h4 | hq'
      · simpa [h1] using hp1
      · simpa [h2] using hp2
      · simpa [h3] using hp3
      · simpa [h4] using hp4
      · exact hqfloor p hq'
    have hlen : 12 ≤ l.length := by simp [l]; omega
    have hlprod : l.prod = multiplier t * q := by
      simp only [l, List.prod_cons, hqp, multiplier]
      ring
    have hpow := list_product_floor a (by linarith) l hlfloor
    have h12pow : a ^ 12 ≤ a ^ l.length := pow_le_pow_right₀ ha hlen
    have hlarge : (N : ℝ) < a ^ 12 := by
      dsimp [a]
      rw [← Real.rpow_natCast (x := (N : ℝ) ^ (417 / 5000 : ℝ))]
      rw [← Real.rpow_mul (Nat.cast_nonneg N)]
      have hh : (1 : ℝ) < (417 / 5000 : ℝ) * (12 : ℝ) := by norm_num
      simpa only [Real.rpow_one, Nat.cast_ofNat] using
        (Real.rpow_lt_rpow_of_exponent_lt hNreal hh)
    have hsmall : (l.prod : ℝ) < N := by rw [hlprod]; exact_mod_cast hprod
    exact (not_lt_of_ge (h12pow.trans hpow)) (hsmall.trans hlarge)


/-- The already verified prime-filtered case follows from the same
literal product bound, without using prime-complement distribution. -/
theorem joint_nonunit_rank {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : Label} (ht : t ∈ jointSelector N E) {q : ℕ}
    (hq : q ∈ (chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)).erase 1) :
    1 ≤ q.primeFactorsList.length ∧ q.primeFactorsList.length ≤ 7 := by
  obtain ⟨hq1,hprod,_,hrough⟩ := nonunit_quotient_data hq
  exact joint_rough_nonunit_rank hN ht hq1 hprod hrough

end
end ImbalancedChen.P5U1011JointOverlap
