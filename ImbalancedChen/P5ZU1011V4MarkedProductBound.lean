import ImbalancedChen.P5ZU1011V4MarkedProductWeight

/-! F086 V4: the actual marked product weights have a uniform bound.
The prime-factor list retains multiplicities, and the projection to the
four prefix slots is injective ONLY inside a fixed product fibre.
SOURCE_ONLY pending strict compilation and kernel replay. -/
namespace ImbalancedChen.P5U1011JointOverlap
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean

def markedFactors (l : Σ _ : Label, ℕ) : List ℕ :=
  l.1.1.1 :: l.1.1.2 :: l.1.2.1 :: l.1.2.2 :: l.2.primeFactorsList

theorem markedFactors_perm {N : ℕ} {E : ℕ × ℕ → Prop}
    {S : Finset Label} (hS : S ⊆ jointSelector N E)
    {l : Σ _ : Label, ℕ} (hl : l ∈ unsiftedNonunitLabels N S) :
    (markedFactors l).Perm (markedNonunitProduct l).primeFactorsList := by
  obtain ⟨ht,hq⟩ := Finset.mem_sigma.mp hl
  obtain ⟨_,hq1,_,_⟩ := Finset.mem_filter.mp hq
  obtain ⟨h1,h2,h3,h4,_,_,_⟩ := joint_carrier_order (hS ht)
  apply Nat.primeFactorsList_unique
  · simp only [markedFactors,List.prod_cons,markedNonunitProduct,multiplier,
      Nat.prod_primeFactorsList (show l.2 ≠ 0 by omega)]
    ring
  · intro p hp
    simp only [markedFactors,List.mem_cons] at hp
    rcases hp with h | h | h | h | h
    · simpa [h] using (mem_chenAdditivePrimeCarrier.mp h1).2.1
    · simpa [h] using (mem_chenAdditivePrimeCarrier.mp h2).2.1
    · simpa [h] using (mem_chenAdditivePrimeCarrier.mp h3).2.1
    · simpa [h] using (mem_chenAdditivePrimeCarrier.mp h4).2.1
    · exact Nat.prime_of_mem_primeFactorsList h

theorem markedNonunitProduct_rank_le {N : ℕ} (hN : 1<N)
    {E : ℕ × ℕ → Prop} {S : Finset Label} (hS : S ⊆ jointSelector N E)
    {l : Σ _ : Label, ℕ} (hl : l ∈ unsiftedNonunitLabels N S) :
    (markedNonunitProduct l).primeFactorsList.length ≤ 11 := by
  obtain ⟨ht,hq⟩ := Finset.mem_sigma.mp hl
  obtain ⟨_,hq1,hprod,hr⟩ := Finset.mem_filter.mp hq
  have hlen := (joint_rough_nonunit_rank hN (hS ht) hq1 hprod hr).2
  have heq := (markedFactors_perm hS hl).length_eq
  simp only [markedFactors,List.length_cons] at heq
  omega

theorem markedNonunitProductWeight_le {N : ℕ} (hN : 1<N)
    {E : ℕ × ℕ → Prop} {S : Finset Label} (hS : S ⊆ jointSelector N E)
    (m : ℕ) : markedNonunitProductWeight N S m ≤ (11:ℝ)^4 := by
  let F := (unsiftedNonunitLabels N S).filter (fun l => markedNonunitProduct l = m)
  let P := m.primeFactorsList.toFinset
  by_cases hF : F.Nonempty
  · obtain ⟨l,hl⟩ := hF
    obtain ⟨hl0,heq⟩ := Finset.mem_filter.mp hl
    have hP : P.card ≤ 11 := by
      have hr := markedNonunitProduct_rank_le hN hS hl0
      rw [heq] at hr
      exact (List.toFinset_card_le m.primeFactorsList).trans hr
    have hmaps : Set.MapsTo (fun l : Σ _ : Label, ℕ => l.1) (↑F : Set (Σ _ : Label, ℕ))
        (↑((P.product P).product (P.product P)) : Set Label) := by
      intro a ha
      have ha' : a ∈ F := ha
      obtain ⟨ha0,haeq⟩ := Finset.mem_filter.mp ha'
      have hp := markedFactors_perm hS ha0
      rw [haeq] at hp
      change a.1 ∈ (P.product P).product (P.product P)
      have hm (x : ℕ) (hx : x ∈ markedFactors a) : x ∈ P :=
        List.mem_toFinset.mpr (hp.mem_iff.mp hx)
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_product.mpr ⟨hm _ (by simp [markedFactors]),hm _ (by simp [markedFactors])⟩
      · exact Finset.mem_product.mpr ⟨hm _ (by simp [markedFactors]),hm _ (by simp [markedFactors])⟩
    have hinj : Set.InjOn (fun l : Σ _ : Label, ℕ => l.1) (↑F : Set (Σ _ : Label, ℕ)) := by
      intro a ha b hb hab
      have ha' : a ∈ F := ha
      have hb' : b ∈ F := hb
      obtain ⟨ha0,haeq⟩ := Finset.mem_filter.mp ha'
      obtain ⟨_,hbeq⟩ := Finset.mem_filter.mp hb'
      have haS := (Finset.mem_sigma.mp ha0).1
      have hpos := joint_multiplier_pos (hS haS)
      rcases a with ⟨t,q⟩
      rcases b with ⟨u,r⟩
      change t = u at hab
      subst u
      have hqr : q = r := Nat.eq_of_mul_eq_mul_left hpos (haeq.trans hbeq.symm)
      subst r
      rfl
    have hc : F.card ≤ ((P.product P).product (P.product P)).card :=
      Finset.card_le_card_of_injOn (fun l : Σ _ : Label, ℕ => l.1) hmaps hinj
    simp only [Finset.product_eq_sprod, Finset.card_product] at hc
    have hbound : F.card ≤ 11^4 := hc.trans (by
      calc
        P.card * P.card * (P.card * P.card) ≤ 11 * 11 * (11 * 11) := by gcongr
        _ = 11^4 := by norm_num)
    change (F.card : ℝ) ≤ (11:ℝ)^4
    exact_mod_cast hbound
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ (11:ℝ)^4
    simp [hempty]

end
end ImbalancedChen.P5U1011JointOverlap
