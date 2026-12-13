import ImbalancedChen.P5ZU1011V4NonunitDictionary
import ImbalancedChen.P5ZU1011V4SubcarrierUnitBudget

/-! F086 V4: the unsifted nonunit mass, before the prime-complement test.
The original tuple labels, cutoff and mask remain unchanged. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

def unsiftedNonunitFibre (N b : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range (N+1)).filter fun q =>
    1 < q ∧ b*q < N ∧ ChenPrimeRough z q

theorem actual_nonunit_eq_unsifted_prime_filter (N b : ℕ) (z : ℝ) :
    (chenSiftedQuotientPrimeSource N b z).erase 1 =
      (unsiftedNonunitFibre N b z).filter (fun q =>
        N-b*q ∈ chenAdditivePrimeCarrier N) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq1,hprod,_,hr⟩ := nonunit_quotient_data hq
    obtain ⟨_,_,P,hPc,he⟩ := (nonunit_quotient_mem_iff z).mp hq
    have hPN := (mem_chenAdditivePrimeCarrier.mp hPc).1
    have hs := (Finset.mem_erase.mp hq).2
    have hc := (Finset.mem_filter.mp hs).1
    have hqN := (chenQuotientPrimeSource_data hc).2.1
    have hP : N-b*q = P := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hq1,hprod,hr⟩,by rw [hP]; exact hPc⟩
  · intro hq
    obtain ⟨hu,hPc⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,hq1,hprod,hr⟩ := Finset.mem_filter.mp hu
    apply (nonunit_quotient_mem_iff z).mpr
    exact ⟨by omega,hr,N-b*q,hPc,by omega⟩

def unsiftedNonunitLabels (N : ℕ) (S : Finset Label) : Finset (Σ _ : Label, ℕ) :=
  S.sigma fun t => unsiftedNonunitFibre N (multiplier t) (t.1.2 : ℝ)

theorem subcarrier_nonunit_eq_prime_filtered_mass (N : ℕ) (S : Finset Label) :
    subcarrierNonunitCount N S =
      (((unsiftedNonunitLabels N S).filter fun l =>
        N-multiplier l.1*l.2 ∈ chenAdditivePrimeCarrier N).card : ℝ) := by
  have hf : (unsiftedNonunitLabels N S).filter (fun l =>
        N-multiplier l.1*l.2 ∈ chenAdditivePrimeCarrier N) =
      S.sigma (fun t => (chenSiftedQuotientPrimeSource N (multiplier t)
        (t.1.2 : ℝ)).erase 1) := by
    ext l
    rw [Finset.mem_filter,unsiftedNonunitLabels,Finset.mem_sigma,Finset.mem_sigma,
      actual_nonunit_eq_unsifted_prime_filter,Finset.mem_filter]
    tauto
  rw [hf]
  simp only [Finset.card_sigma,Nat.cast_sum,subcarrierNonunitCount]

end
end ImbalancedChen.P5U1011JointOverlap

