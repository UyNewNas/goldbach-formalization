import ImbalancedChen.P3BTaggedWideBrunUpperTerminal

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Part3 Part3.M001
open scoped BigOperators
open private bdh_orthogonal from ImbalancedChen.P3BM001BDHCharacters

/-- The original conductor projection kernel before summing the two rows. -/
def highProductKernel (R N q x : ℕ) : ℂ :=
  (∑ chi ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
      (fun chi => R < chi.conductor),
    chi (N : ZMod q) * star (chi (x : ZMod q))) / (q.totient : ℂ)

theorem highDiscrepancy_eq_productKernel (R N q : ℕ) (d : MediumAtom) :
    highDiscrepancy R N d q =
      ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier,
        d.alpha n * d.beta m * highProductKernel R N q (n*m) := by
  unfold highDiscrepancy highProductKernel bdhAmplitude
  simp only [if_pos (Nat.coprime_one_right _), mul_sum, sum_mul, mul_div_assoc, sum_div]
  calc
    _ = ∑ chi ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
        (fun chi => R < chi.conductor),
        ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier,
          chi (N : ZMod q) * (d.alpha n * star (chi (n : ZMod q))) *
            (d.beta m * (star (chi (m : ZMod q)) / (q.totient : ℂ))) := by
      apply sum_congr rfl
      intro chi _
      rw [sum_comm]
    _ = ∑ n ∈ d.alphaCarrier,
        ∑ chi ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
          (fun chi => R < chi.conductor),
          ∑ m ∈ d.betaCarrier,
            chi (N : ZMod q) * (d.alpha n * star (chi (n : ZMod q))) *
              (d.beta m * (star (chi (m : ZMod q)) / (q.totient : ℂ))) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro n _
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro chi _
      rw [Nat.cast_mul, map_mul, star_mul]
      ring

private theorem highProductKernel_norm_le_one (R N q x : ℕ) (hq : 0 < q) :
    ‖highProductKernel R N q x‖ ≤ 1 := by
  have hc : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    have h := bdh_orthogonal hq 1 1
    simp [Nat.ModEq.refl] at h
    exact_mod_cast h
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold highProductKernel
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  calc
    _ ≤ ∑ chi ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
        (fun chi => R < chi.conductor),
        ‖chi (N : ZMod q) * star (chi (x : ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ _chi ∈ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
        (fun chi => R < chi.conductor), (1:ℝ) := by
      apply sum_le_sum
      intro chi _
      rw [norm_mul, norm_star]
      exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _)
        (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_le_card (fun chi hchi => mem_univ chi)).trans_eq hc

/-- Exact-product contribution to the same high-conductor projection. -/
def highExactProduct (R N q : ℕ) (d : MediumAtom) : ℂ :=
  ∑ n ∈ d.alphaCarrier, ∑ m ∈ d.betaCarrier with n*m = N,
    d.alpha n * d.beta m * highProductKernel R N q (n*m)

theorem highExactProduct_norm_le (R N q : ℕ) (d : MediumAtom)
    (hN : 0 < N) (hq : 0 < q)
    (ha : ∀ n ∈ d.alphaCarrier, ‖d.alpha n‖ ≤ 1)
    (hb : ∀ m ∈ d.betaCarrier, ‖d.beta m‖ ≤ (m.divisors.card : ℝ)^11) :
    ‖highExactProduct R N q d‖ ≤ (N.divisors.card : ℝ)^12 := by
  classical
  let S := (d.alphaCarrier ×ˢ d.betaCarrier).filter (fun p => p.1*p.2 = N)
  have hEq : highExactProduct R N q d =
      ∑ p ∈ S, d.alpha p.1 * d.beta p.2 * highProductKernel R N q (p.1*p.2) := by
    unfold highExactProduct S
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro n _
    rw [sum_filter]
  have hcard : S.card ≤ N.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      have hp' := (mem_filter.mp hp).2
      exact Nat.mem_divisors.mpr ⟨⟨p.2,hp'.symm⟩,hN.ne'⟩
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
    _ ≤ ∑ p ∈ S, ‖d.alpha p.1 * d.beta p.2 * highProductKernel R N q (p.1*p.2)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, (N.divisors.card : ℝ)^11 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨hn,hm⟩ := mem_product.mp hp
      have hdiv : p.2.divisors ⊆ N.divisors := by
        intro t ht
        exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ht).1.trans
          ⟨p.1,by rw [mul_comm]; exact he.symm⟩,hN.ne'⟩
      have hdc : (p.2.divisors.card : ℝ) ≤ N.divisors.card := by exact_mod_cast card_le_card hdiv
      rw [norm_mul, norm_mul]
      calc
        _ ≤ (1 * (p.2.divisors.card : ℝ)^11) * 1 :=
          mul_le_mul (mul_le_mul (ha _ hn) (hb _ hm) (norm_nonneg _) (by norm_num))
            (highProductKernel_norm_le_one R N q _ hq) (by positivity) (by positivity)
        _ ≤ _ := by simpa only [one_mul,mul_one] using pow_le_pow_left₀ (Nat.cast_nonneg _) hdc 11
    _ = (S.card : ℝ)*(N.divisors.card : ℝ)^11 := by simp
    _ ≤ (N.divisors.card : ℝ)*(N.divisors.card : ℝ)^11 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
