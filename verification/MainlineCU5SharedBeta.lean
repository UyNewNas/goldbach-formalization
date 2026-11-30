import ImbalancedChen.P5OriginalU5ProjectionReserve

open Filter ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite

example {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, 0 < β → β < 1 / 8 → β < b →
      ∀ᶠ N : ℕ in atTop, Even N → ∀ P : (ℕ × ℕ) → List ℕ → Bool,
        fullProjectedMainSum N P - projectionReserve N η ≤ mainSum N β P :=
  projection_for_every_small_beta hη

#print axioms projection_for_every_small_beta
