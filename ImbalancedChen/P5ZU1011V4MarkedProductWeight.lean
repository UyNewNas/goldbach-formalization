import ImbalancedChen.P5ZU1011V4UnsiftedNonunit
import ImbalancedChen.P5ZU1011V4NonunitRank

/-! F086 V4: the exact product weight for the original marked
nonunit family. No prime-complement distribution assumption.
SOURCE_ONLY pending strict compilation and kernel replay. -/
namespace ImbalancedChen.P5U1011JointOverlap
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean

def markedNonunitProduct (l : Σ _ : Label, ℕ) : ℕ :=
  multiplier l.1 * l.2

def markedNonunitProductWeight (N : ℕ) (S : Finset Label) (m : ℕ) : ℝ :=
  (((unsiftedNonunitLabels N S).filter
    (fun l => markedNonunitProduct l = m)).card : ℝ)

theorem markedNonunitProduct_lt {N : ℕ} {S : Finset Label}
    {l : Σ _ : Label, ℕ} (hl : l ∈ unsiftedNonunitLabels N S) :
    markedNonunitProduct l < N := by
  obtain ⟨_,hq⟩ := Finset.mem_sigma.mp hl
  exact (Finset.mem_filter.mp hq).2.2.1

theorem markedNonunitProductWeight_nonneg (N : ℕ) (S : Finset Label) (m : ℕ) :
    0 ≤ markedNonunitProductWeight N S m := Nat.cast_nonneg _

theorem markedNonunitProduct_weighted_Fubini (N : ℕ) (S : Finset Label) (H : ℕ → ℝ) :
    (∑ m ∈ Finset.range N, markedNonunitProductWeight N S m * H m) =
      ∑ l ∈ unsiftedNonunitLabels N S, H (markedNonunitProduct l) := by
  have hmap : ∀ l ∈ unsiftedNonunitLabels N S,
      markedNonunitProduct l ∈ Finset.range N :=
    fun l hl => Finset.mem_range.mpr (markedNonunitProduct_lt hl)
  simpa only [markedNonunitProductWeight,Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_fiberwise_of_maps_to' hmap H

theorem markedNonunitProduct_weight_mass (N : ℕ) (S : Finset Label) :
    (∑ m ∈ Finset.range N, markedNonunitProductWeight N S m) =
      ((unsiftedNonunitLabels N S).card : ℝ) := by
  simpa only [mul_one,Finset.sum_const,nsmul_eq_mul] using
    markedNonunitProduct_weighted_Fubini N S (fun _ => 1)

theorem markedNonunitProduct_weighted_prime_gate (N : ℕ) (S : Finset Label) :
    (∑ m ∈ Finset.range N,
      if N-m ∈ chenAdditivePrimeCarrier N then markedNonunitProductWeight N S m else 0) =
        subcarrierNonunitCount N S := by
  have h := markedNonunitProduct_weighted_Fubini N S
    (fun m => if N-m ∈ chenAdditivePrimeCarrier N then (1 : ℝ) else 0)
  have hleft : (∑ m ∈ Finset.range N, markedNonunitProductWeight N S m *
      (if N-m ∈ chenAdditivePrimeCarrier N then (1 : ℝ) else 0)) =
      ∑ m ∈ Finset.range N,
        if N-m ∈ chenAdditivePrimeCarrier N then markedNonunitProductWeight N S m else 0 := by
    apply Finset.sum_congr rfl
    intro m _
    split <;> simp_all
  rw [hleft] at h
  rw [subcarrier_nonunit_eq_prime_filtered_mass N S]
  have hr : (∑ l ∈ unsiftedNonunitLabels N S,
      if N-markedNonunitProduct l ∈ chenAdditivePrimeCarrier N then (1 : ℝ) else 0) =
      (((unsiftedNonunitLabels N S).filter fun l =>
        N-multiplier l.1*l.2 ∈ chenAdditivePrimeCarrier N).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [markedNonunitProduct]
  exact h.trans hr

theorem markedNonunitProduct_progression_Fubini (N d : ℕ) (S : Finset Label) :
    (∑ m ∈ Finset.range N,
      if Nat.ModEq d m N then markedNonunitProductWeight N S m else 0) =
      ∑ l ∈ unsiftedNonunitLabels N S,
        if Nat.ModEq d (markedNonunitProduct l) N then (1 : ℝ) else 0 := by
  have h := markedNonunitProduct_weighted_Fubini N S
    (fun m => if Nat.ModEq d m N then (1 : ℝ) else 0)
  convert h using 1
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : Nat.ModEq d m N <;> simp [hm]

end
end ImbalancedChen.P5U1011JointOverlap
