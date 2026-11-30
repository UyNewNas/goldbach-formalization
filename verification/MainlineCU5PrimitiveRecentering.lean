import ImbalancedChen.P5OriginalU5PrimitiveRecentering

open Filter ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite
open scoped BigOperators

example {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (P : (ℕ × ℕ) → List ℕ → Bool)
    (hw : smallCutoff N β ≤ cutoff N) {q : ℕ} (hq : q ∈ physicalModuli N β P) :
    q ∈ (sieveProduct N N).divisors := physicalModuli_mem_primorial hN P hw hq

example (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ β : ℝ, 0 < β → β < 1 / 8 →
      ∀ P : (ℕ × ℕ) → List ℕ → Bool, ∀ S ⊆ physicalModuli N β P,
        |(∑ q ∈ S, physicalRho N β P q * chenQuotientPrimeAPError N
          ((chenPrimePrefix N).card : ℝ) q) -
          ∑ q ∈ S, physicalRho N β P q *
            finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q| ≤
          δ * singularNormalization N := eventually_abs_prefixAP_sub_primitive_le δ hδ

#print axioms eventually_abs_prefixAP_sub_primitive_le
