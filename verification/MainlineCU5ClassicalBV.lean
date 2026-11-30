import ImbalancedChen.P5OriginalU5NormalizedClassical

open Filter ImbalancedChen ImbalancedChen.P5OriginalU5CausalFinite

example (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ β : ℝ, 0 < β → β < 1 / 8 → ∀ P : (ℕ × ℕ) → List ℕ → Bool,
        mainSum N β P + classicalComplement B N β P - δ * singularNormalization N ≤
          currentChenUpsilon5 N :=
  eventually_originalU5_lower_classical_paid δ hδ

#print axioms eventually_originalU5_lower_classical_paid

example (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ β : ℝ, 0 < β → β < 1 / 8 → β < b →
      ∀ᶠ N : ℕ in atTop, Even N → ∀ P : (ℕ × ℕ) → List ℕ → Bool,
        fullProjectedMainSum N P - projectionReserve N η +
          classicalComplement B N β P - δ * singularNormalization N ≤ currentChenUpsilon5 N :=
  eventually_originalU5_projected_lower_classical_paid η δ hη hδ

#print axioms eventually_originalU5_projected_lower_classical_paid

example (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ β : ℝ, 0 < β → β < 1 / 8 → β < b →
      ∀ᶠ N : ℕ in atTop, Even N → ∀ P : (ℕ × ℕ) → List ℕ → Bool,
        fullProjectedMainSum N P + primitiveClassicalComplement B N β P -
          δ * singularNormalization N ≤ currentChenUpsilon5 N :=
  eventually_originalU5_normalized_count_beyond_classical δ hδ

#print axioms eventually_originalU5_normalized_count_beyond_classical
