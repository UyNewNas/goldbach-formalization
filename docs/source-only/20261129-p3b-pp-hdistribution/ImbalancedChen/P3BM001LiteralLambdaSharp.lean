import ImbalancedChen.P3BM001ActualLambda

/-!
# The manuscript's sharp divisor bound for the actual Lambda

Canonical smooth/rough uniqueness identifies the coefficient with a sum
over actual physical pairs. For fixed d,r those pairs form a subset of
the divisor antidiagonal of d*r. All original complex phases are retained.
-/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

/-- The literal coefficient is the original physical coefficient slice. -/
theorem literalLambda_eq_selectedModuli (a : MediumAtom) (z : ℝ)
    (Is It Iu Iv : Finset ℕ) (d r : ℕ)
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v) :
    literalLambda a Is It Iu Iv d r =
      ∑ p ∈ selectedModuli a z {d} {r} Is It Iu Iv,
        a.gamma2 p.1 * a.gamma3 p.2 := by
  rw [sum_selectedModuli_eq_lambdaFactorTuples a z {d} {r} Is It Iu Iv
    hQ2 hQ3 hIs hIt hIu hIv]
  simpa only [sum_singleton, mul_one, lambdaFactorTuples, sum_filter,
    sum_product, physicalFactors] using
    (literalLambda_sum_reindex a {d} {r} Is It Iu Iv
      (fun s hs => (hIs s hs).1) (fun t ht => (hIt t ht).1)
      (fun u hu => (hIu u hu).1) (fun v hv => (hIv v hv).1)
      (fun _ _ => (1 : ℂ)))

/-- Literal `ana:Lambda`: the original unit-bounded complex coefficients
give tau(d*r), using smooth/rough uniqueness rather than squarefreeness. -/
theorem literalLambda_norm_le_tau_product (a : MediumAtom) (z : ℝ)
    (Is It Iu Iv : Finset ℕ) (d r : ℕ)
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    (hIs : ∀ s ∈ Is, IsSmooth z s) (hIt : ∀ t ∈ It, IsSmooth z t)
    (hIu : ∀ u ∈ Iu, IsRough z u) (hIv : ∀ v ∈ Iv, IsRough z v)
    (h2 : ∀ n ∈ factorCarrier a.Q2, ‖a.gamma2 n‖ ≤ 1)
    (h3 : ∀ n ∈ factorCarrier a.Q3, ‖a.gamma3 n‖ ≤ 1) :
    ‖literalLambda a Is It Iu Iv d r‖ ≤ ((d * r).divisors.card : ℝ) := by
  have hpos {Q : ℝ} (hQ : 1 ≤ Q) {n : ℕ}
      (hn : n ∈ factorCarrier Q) : 0 < n := by
    have hQn : Q ≤ (n : ℝ) := (Nat.le_ceil Q).trans
      (by exact_mod_cast (mem_Icc.mp hn).1)
    exact_mod_cast (zero_lt_one.trans_le (hQ.trans hQn))
  let S := selectedModuli a z {d} {r} Is It Iu Iv
  have hsub : S ⊆ (d * r).divisorsAntidiagonal := by
    intro p hp
    obtain ⟨hp, _, _, _, _, hd, hr⟩ := mem_filter.mp hp
    obtain ⟨hp2, hp3⟩ := mem_product.mp hp
    have hp2pos := hpos hQ2 hp2
    have hp3pos := hpos hQ3 hp3
    have heq : p.1 * p.2 = d * r := by
      calc
        _ = (smoothPart z p.1 * roughPart z p.1) *
            (smoothPart z p.2 * roughPart z p.2) := by
          rw [smoothPart_mul_roughPart z hp2pos, smoothPart_mul_roughPart z hp3pos]
        _ = (smoothPart z p.1 * smoothPart z p.2) *
            (roughPart z p.1 * roughPart z p.2) := by ac_rfl
        _ = _ := by rw [mem_singleton.mp hd, mem_singleton.mp hr]
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨heq, by rw [← heq]; exact Nat.mul_ne_zero hp2pos.ne' hp3pos.ne'⟩
  have hcard : (d * r).divisorsAntidiagonal.card = (d * r).divisors.card := by
    rw [← Nat.map_div_right_divisors]
    exact card_map _
  rw [literalLambda_eq_selectedModuli a z Is It Iu Iv d r hQ2 hQ3 hIs hIt hIu hIv]
  calc
    _ ≤ ∑ p ∈ S, ‖a.gamma2 p.1 * a.gamma3 p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp2, hp3⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [norm_mul]
      exact (mul_le_mul (h2 _ hp2) (h3 _ hp3) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    _ = (S.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (card_le_card hsub).trans_eq hcard

end
end ImbalancedChen.Part3.M001
