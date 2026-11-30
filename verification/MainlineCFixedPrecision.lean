import ImbalancedChen.P5OriginalFixedPrecisionCount

open Filter ImbalancedChen ImbalancedChen.P5OriginalCoefficientArithmetic

/- The eight hypotheses are charged at one rational precision and use the same
mask for U6 and U11. Both count conclusions must follow from these hypotheses. -/
example
    (E : ℕ → ℕ × ℕ → Prop)
    (hstarts : ∀ᶠ N : ℕ in atTop, Even N →
      (originalGroupedStarts - 1 / 10000000000) * singularNormalization N ≤
        3 * currentChenUpsilon1 N + currentChenUpsilon2 N)
    (h34 : ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon3 N + currentChenUpsilon4 N ≤
        (originalGroupedU34 + 1 / 10000000000) * singularNormalization N)
    (h5 : ∀ᶠ N : ℕ in atTop, Even N →
      (savedL5 - 1 / 10000000000) * singularNormalization N ≤ currentChenUpsilon5 N)
    (h6 : ∀ᶠ N : ℕ in atTop, Even N →
      (originalRetainedL6 - 1 / 10000000000) * singularNormalization N ≤
        currentChenUpsilon6 N (E N))
    (h7 : ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon7 N ≤
        (U7Envelope fixedProductDensityCoefficient + 1 / 10000000000) * singularNormalization N)
    (h8 : ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon8 N ≤
        (U8Envelope fixedProductDensityCoefficient + 1 / 10000000000) * singularNormalization N)
    (h9 : ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon9 N ≤
        (U9Envelope fixedProductDensityCoefficient + 1 / 10000000000) * singularNormalization N)
    (h1011 : ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon10 N + currentChenUpsilon11 N (E N) ≤
        (originalJointRawCost fixedProductDensityCoefficient + 2 * (1 / 10000000000)) *
          singularNormalization N) :
    (∀ᶠ N : ℕ in atTop, Even N → currentC * singularNormalization N ≤ (D12 N : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (currentC - ε) * singularNormalization N ≤ (D12 N : ℝ)) :=
  ⟨eventual_D12_of_fixed_precision_original_grouped_suppliers E hstarts h34 h5 h6 h7 h8 h9 h1011,
    eventual_D12_lower_of_fixed_precision_original_grouped_suppliers E hstarts h34 h5 h6 h7 h8 h9
      h1011⟩

#print axioms eventual_D12_of_fixed_precision_original_grouped_suppliers
#print axioms eventual_D12_lower_of_fixed_precision_original_grouped_suppliers
