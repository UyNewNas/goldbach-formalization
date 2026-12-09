import ImbalancedChen.P3BActualHighKernelPool
namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001 AnalyticNumberTheory.LargeSieve
open scoped BigOperators
/-- The coefficient of one actual product, retaining both rows. -/
def actualProductCoefficient (d : MediumAtom) (x : ℕ) : ℂ :=
  ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with n*m = x, d.alpha n*d.beta m

theorem actualProductCoefficient_norm_le (d : MediumAtom) (x : ℕ)
    (hx : 0 < x)
    (ha : ∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1)
    (hb : ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ)^11) :
    ‖actualProductCoefficient d x‖ ≤ (x.divisors.card : ℝ)^12 := by
  classical
  let S := (d.alphaCarrier ×ˢ d.betaCarrier).filter (fun p => p.1*p.2 = x)
  have hEq : actualProductCoefficient d x =
      ∑ p ∈ S, d.alpha p.1 * d.beta p.2 := by
    unfold actualProductCoefficient S
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro n _
    rw [sum_filter]
  have hcard : S.card ≤ x.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      exact Nat.mem_divisors.mpr ⟨⟨p.2,hp'.symm⟩,hx.ne'⟩
    · intro p hp p' hp' h
      have hp1 := (mem_filter.mp hp).2
      have hp2 := (mem_filter.mp hp').2
      have hpos : 0 < p.1 := by
        by_contra hh
        have hz : p.1 = 0 := by omega
        simp [hz] at hp1
        omega
      exact Prod.ext h (Nat.mul_left_cancel hpos (by rw [hp1, h, hp2]))
  rw [hEq]
  calc
    _ ≤ ∑ p ∈ S, ‖d.alpha p.1 * d.beta p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, (x.divisors.card : ℝ)^11 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨hn,hm⟩ := mem_product.mp hp
      have hdiv : p.2.divisors ⊆ x.divisors := by
        intro t ht
        exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ht).1.trans
          ⟨p.1,by rw [mul_comm]; exact he.symm⟩,hx.ne'⟩
      have hdc : (p.2.divisors.card : ℝ) ≤ x.divisors.card := by exact_mod_cast card_le_card hdiv
      rw [norm_mul]
      calc
        _ ≤ 1 * (p.2.divisors.card : ℝ)^11 :=
          mul_le_mul (ha _ hn) (hb _ hm) (norm_nonneg _) (by norm_num)
        _ ≤ _ := by simpa only [one_mul] using pow_le_pow_left₀ (Nat.cast_nonneg _) hdc 11
    _ = (S.card : ℝ)*(x.divisors.card : ℝ)^11 := by simp
    _ ≤ (x.divisors.card : ℝ)*(x.divisors.card : ℝ)^11 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

def nearProductSet (N W : ℕ) : Finset ℕ := (Icc (N-W) (N+W)).erase N

def highNearProduct (R N q W : ℕ) (d : MediumAtom) : ℂ :=
  ∑ x ∈ nearProductSet N W, actualProductCoefficient d x * highProductKernel R N q x

/-- The new near product term is the literal restriction of the original
two-row product-kernel expansion. -/
theorem highNearProduct_eq_restricted (R N q W : ℕ) (d : MediumAtom) :
    highNearProduct R N q W d =
      ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with n*m ∈ nearProductSet N W,
        d.alpha n*d.beta m*highProductKernel R N q (n*m) := by
  unfold highNearProduct actualProductCoefficient
  simp only [sum_mul, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  simp_rw [ite_mul, zero_mul]
  calc
    _ = ∑ x ∈ nearProductSet N W, if x = n*m then
        d.alpha n*d.beta m*highProductKernel R N q x else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : n*m = x
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    _ = _ := by rw [Finset.sum_ite_eq']

/-- Pay the original near-product pool using the new conductor kernel
bound before the final owner aggregation. -/
theorem highNearProduct_pool_le (R N Q W : ℕ) (d : MediumAtom)
    (hR : 1 ≤ R) (hW : W < N)
    (ha : ∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1)
    (hb : ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ)^11) :
    (∑ q ∈ Icc 1 Q, ‖highNearProduct R N q W d‖) ≤
      ∑ x ∈ nearProductSet N W,
        (x.divisors.card : ℝ)^12 *
          ((((N:ℤ)-(x:ℤ)).natAbs.divisors.card : ℝ) * conductorHarmonicFactor Q ^ 4) := by
  unfold highNearProduct
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ x ∈ nearProductSet N W,
        ‖actualProductCoefficient d x‖ * ‖highProductKernel R N q x‖ := by
      apply sum_le_sum
      intro q _
      simpa only [norm_mul] using (norm_sum_le (nearProductSet N W)
        (fun x => actualProductCoefficient d x * highProductKernel R N q x))
    _ = ∑ x ∈ nearProductSet N W, ‖actualProductCoefficient d x‖ *
        ∑ q ∈ Icc 1 Q, ‖highProductKernel R N q x‖ := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have hx' := mem_erase.mp hx
      have hxpos : 0 < x := by have := (mem_Icc.mp hx'.2).1; omega
      exact mul_le_mul (actualProductCoefficient_norm_le d x hxpos ha hb)
        (highProductKernel_pool_le R N x Q hR hx'.1) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
