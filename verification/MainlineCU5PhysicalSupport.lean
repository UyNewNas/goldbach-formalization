import ImbalancedChen.P5OriginalU5PhysicalSupport

open ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite
open scoped BigOperators

example {N : ℕ} {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) {q : ℕ} (hq : q ∈ physicalModuli N β P) :
    0 < q ∧ Squarefree q ∧ q.Coprime N := physicalModuli_data P hw hq

example {N : ℕ} {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) {q : ℕ} (hq : q ∈ physicalModuli N β P) :
    |physicalRho N β P q| ≤ 1 := physicalRho_abs_le_one P hw hq

example {N : ℕ} {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) :
    signedPrimitiveSum N β P = ∑ q ∈ physicalModuli N β P, physicalRho N β P q *
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q :=
  signedPrimitiveSum_eq_physical P hw

#print axioms signedPrimitiveSum_eq_physical
