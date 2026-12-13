import ImbalancedChen.P5ZU1011V4JointUnitBudget

/-! F086 V4: literal nonunit quotient/product dictionary.
The original centre mask, cutoff and outer labels are unchanged.
No rough asymptotic or positive-product distribution is asserted. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

theorem nonunit_quotient_mem_iff {N b q : ℕ} (z : ℝ) :
    q ∈ (chenSiftedQuotientPrimeSource N b z).erase 1 ↔
      q ≠ 1 ∧ ChenPrimeRough z q ∧
        ∃ P ∈ chenAdditivePrimeCarrier N, b * q = N - P := by
  constructor
  · intro hq
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hq
    obtain ⟨hc, hr⟩ := Finset.mem_filter.mp hs
    obtain ⟨P, hP, he⟩ := Finset.mem_image.mp hc
    obtain ⟨hPc, hd⟩ := mem_chenQuotientPrimeCarrier.mp hP
    refine ⟨hne, hr, P, hPc, ?_⟩
    rw [← he]
    exact Nat.mul_div_cancel' hd
  · rintro ⟨hne, hr, P, hPc, he⟩
    have hd : b ∣ N - P := ⟨q, he.symm⟩
    have hb : 0 < b := by
      have hPN := (mem_chenAdditivePrimeCarrier.mp hPc).1
      by_contra! hz
      have hzero : b = 0 := by omega
      simp [hzero] at he
      omega
    have hq : (N - P) / b = q := by
      rw [← he, Nat.mul_comm]
      exact Nat.mul_div_cancel q hb
    apply Finset.mem_erase.mpr
    refine ⟨hne, Finset.mem_filter.mpr ⟨?_, hr⟩⟩
    exact Finset.mem_image.mpr ⟨P, mem_chenQuotientPrimeCarrier.mpr ⟨hPc,hd⟩, hq⟩

theorem nonunit_quotient_data {N b q : ℕ} {z : ℝ}
    (hq : q ∈ (chenSiftedQuotientPrimeSource N b z).erase 1) :
    1 < q ∧ b * q < N ∧ Nat.Coprime q N ∧ ChenPrimeRough z q := by
  obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hq
  obtain ⟨hc, hr⟩ := Finset.mem_filter.mp hs
  obtain ⟨hp, _, hcop⟩ := chenQuotientPrimeSource_data hc
  obtain ⟨_, _, P, hPc, he⟩ := (nonunit_quotient_mem_iff z).mp hq
  have hPpos := (mem_chenAdditivePrimeCarrier.mp hPc).2.1.pos
  have hPN := (mem_chenAdditivePrimeCarrier.mp hPc).1
  exact ⟨by omega, by omega, hcop, hr⟩

/-- The exact marked nonunit family; equal products in distinct fibres
are deliberately retained. -/
def jointNonunitLabels (N : ℕ) (E : ℕ × ℕ → Prop) : Finset (Σ _ : Label, ℕ) :=
  (jointSelector N E).sigma fun t =>
    (chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : ℝ)).erase 1

theorem jointNonunitLabels_card (N : ℕ) (E : ℕ × ℕ → Prop) :
    ((jointNonunitLabels N E).card : ℝ) = actualNonunitCount N E := by
  simp only [jointNonunitLabels, Finset.card_sigma, Nat.cast_sum, actualNonunitCount]

end
end ImbalancedChen.P5U1011JointOverlap

