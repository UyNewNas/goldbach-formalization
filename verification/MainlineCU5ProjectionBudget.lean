import ImbalancedChen.P5OriginalU5ProjectionBudget

open Filter ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite

example : ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, 0 ≤ η →
    projectionReserve N η ≤ (A * η) * singularNormalization N := eventual_projection_reserve

#print axioms eventual_projection_reserve
