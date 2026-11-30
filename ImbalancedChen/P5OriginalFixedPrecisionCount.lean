import ImbalancedChen.P5OriginalFixedDensitySupplierAssembly

/-!
# Fixed-precision count for the eight original supplier groups

The numerical reserve pays for one common precision in the original signed
ledger and for the selector-uniform transfer to the count. The U6 and U11
bounds use the same mask, and the joint U10/U11 hypothesis uses the raw cost.
-/

namespace ImbalancedChen.P5OriginalCoefficientArithmetic

open Filter

private theorem fixed_original_grouped_slack :
    originalGroupedCoefficient fixedProductDensityCoefficient - 4 * currentC =
      66052441115769238346185607862693701323121393 /
        16559931185156221819960310367445761256325120000000000 := by
  have hslack := exact_currentC_slack
  change adoptedReconstruction - 2 * eachReserve - currentC = adoptedSlack at hslack
  calc
    _ = 4 * (adoptedSlack - finalFeedbackSlope * allowedDensityDelta) := by
      rw [originalGroupedCoefficient_exact, fixedProductDensityCoefficient,
        density_coefficient_extra_loss]
      linarith only [hslack]
    _ = _ := by
      rw [finalFeedbackSlope_value]
      norm_num [adoptedSlack, allowedDensityDelta]

section

variable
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
          singularNormalization N)

include hstarts h34 h5 h6 h7 h8 h9 h1011

/-- One eventual estimate at the stated precision for each original group
gives the eventual count at the exact coefficient `currentC`. -/
theorem eventual_D12_of_fixed_precision_original_grouped_suppliers :
    ∀ᶠ N : ℕ in atTop, Even N → currentC * singularNormalization N ≤ (D12 N : ℝ) := by
  have hbudget : (1 / 500000000 : ℝ) ≤
      originalGroupedCoefficient fixedProductDensityCoefficient - 4 * currentC := by
    rw [fixed_original_grouped_slack]
    norm_num
  have hcoefficient : 4 * currentC + (1 / 500000000 : ℝ) ≤
      originalGroupedCoefficient fixedProductDensityCoefficient := by
    linarith only [hbudget]
  have hbridge := eventually_currentChenPairedPrimeSum_sub_normalized_error_le_four_D12
    (1 / 1000000000) (by norm_num)
  filter_upwards [hstarts, h34, h5, h6, h7, h8, h9, h1011, hbridge,
    eventually_singularNormalization_pos] with
    N hNstarts hN34 hN5 hN6 hN7 hN8 hN9 hN1011 hNbridge hH
  intro hEven
  have hweakening :
      originalJointRawCost fixedProductDensityCoefficient + 2 * (1 / 10000000000) ≤
        originalJointFinalCost fixedProductDensityCoefficient + 2 * (1 / 10000000000) := by
    linarith only [originalJointFinalCost_is_weakening fixedProductDensityCoefficient]
  have hNJoint := (hN1011 hEven).trans (mul_le_mul_of_nonneg_right hweakening hH.le)
  have hmean :
      (originalGroupedCoefficient fixedProductDensityCoefficient - (1 / 1000000000 : ℝ)) *
        singularNormalization N ≤ currentChenPairedPrimeSum N (E N) := by
    rw [currentChenPairedPrimeSum_eq_upsilon]
    dsimp [originalGroupedCoefficient]
    nlinarith only [hNstarts hEven, hN34 hEven, hN5 hEven, hN6 hEven, hN7 hEven,
      hN8 hEven, hN9 hEven, hNJoint]
  have hscaled := mul_le_mul_of_nonneg_right hcoefficient hH.le
  linarith only [hscaled, hmean, hNbridge (E N)]

/-- The fixed precision count supplies the eventual lower input of the
original terminal theorem for every positive epsilon. -/
theorem eventual_D12_lower_of_fixed_precision_original_grouped_suppliers :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (currentC - ε) * singularNormalization N ≤ (D12 N : ℝ) := by
  intro ε hε
  filter_upwards [eventual_D12_of_fixed_precision_original_grouped_suppliers
    E hstarts h34 h5 h6 h7 h8 h9 h1011, eventually_singularNormalization_pos] with N hN hH
  intro hEven
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) hH.le).trans (hN hEven)

end
end ImbalancedChen.P5OriginalCoefficientArithmetic
