import ImbalancedChen.P3BActualSmoothProjectedCharts
import ImbalancedChen.P5ActualRoughHeathBrownWords

/-!
# Literal rough words for each original Heath–Brown order

Each signed order in the rank-two chart uses the same real Möbius cutoff
and the same roughness condition as its ordered factor occurrences.
-/

namespace ImbalancedChen.P3BActualSmoothProjectedOrderWords

noncomputable section
open scoped BigOperators ArithmeticFunction.zeta
open Part3 Part3.RoughSlotCharacterLift20261026b
open P5Z.RealTruncatedMobiusSupport P5Z.RealCutoffHeathBrownThree
open P5Z.LiteralHeathBrownOccurrenceWords P5Z.ActualRoughHeathBrownWords
open P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff P3BActualSmoothProjectedCharts

private theorem heathBrownThreeTerm_eq_signed_term (y : ℝ) (j : Fin 3) (n : ℕ) :
    heathBrownThreeTerm y j n =
      ((-1 : ℝ) ^ j.val * (Nat.choose 3 (j.val + 1) : ℝ)) * term y j.val n := by
  have hMu : heathBrownTruncatedMoebius y = muTrunc y := rfl
  fin_cases j
  · have hProduct : heathBrownTruncatedMoebius y * ArithmeticFunction.log = term y 0 := by
      rw [hMu]
      unfold term
      ring
    change 3 * (heathBrownTruncatedMoebius y * ArithmeticFunction.log) n =
      ((-1 : ℝ) ^ (0 : ℕ) * (Nat.choose 3 (0 + 1) : ℝ)) * term y 0 n
    rw [hProduct]
    norm_num [Nat.choose]
  · have hProduct : heathBrownTruncatedMoebius y ^ 2 * (ζ : ArithmeticFunction ℝ) *
          ArithmeticFunction.log = term y 1 := by
      rw [hMu]
      unfold term
      ring
    change (-3 : ℝ) *
        (heathBrownTruncatedMoebius y ^ 2 * (ζ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n =
      ((-1 : ℝ) ^ (1 : ℕ) * (Nat.choose 3 (1 + 1) : ℝ)) * term y 1 n
    rw [hProduct]
    norm_num [Nat.choose]
  · have hProduct : heathBrownTruncatedMoebius y ^ 3 * (ζ : ArithmeticFunction ℝ) ^ 2 *
          ArithmeticFunction.log = term y 2 := by
      rw [hMu]
      unfold term
      ring
    change (heathBrownTruncatedMoebius y ^ 3 * (ζ : ArithmeticFunction ℝ) ^ 2 *
        ArithmeticFunction.log) n =
      ((-1 : ℝ) ^ (2 : ℕ) * (Nat.choose 3 (2 + 1) : ℝ)) * term y 2 n
    rw [hProduct]
    norm_num [Nat.choose]

/-- The exact expansion of one of the three signed orders on one original
coordinate. The factor words are ordered and retain repeated occurrences. -/
theorem heathBrownThreeTerm_mul_roughOneSlot_eq_sum_words
    {z : ℝ} (hz : 0 ≤ z) (y : ℝ) (j : Fin 3) (n : ℕ) :
    (heathBrownThreeTerm y j n : ℂ) * roughOneSlot z n =
      (((-1 : ℝ) ^ j.val * (Nat.choose 3 (j.val + 1) : ℝ) : ℝ) : ℂ) *
        ∑ ps ∈ factorTuples (2 * (j.val + 1)) n,
          roughTupleWeight z y (roles j.val) ps := by
  rw [heathBrownThreeTerm_eq_signed_term, Complex.ofReal_mul, mul_assoc]
  congr 1
  have hTerm := list_product_coefficient (hbWord y j.val) n
  rw [hbWord_product, hbWord_length] at hTerm
  rw [hTerm, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ps hps
  exact (actual_word_mask hz y j.val n ps hps).symm

/-- The complete-product roughness mask is the product of the two
original-coordinate masks. -/
theorem cast_rough_indicator_mul_eq_roughOneSlot_mul
    {z : ℝ} (hz : 0 ≤ z) (n m : ℕ) :
    Complex.ofReal (if (n * m).Coprime (smallProduct z) then 1 else 0) =
      roughOneSlot z n * roughOneSlot z m := by
  calc
    _ = roughOneSlot z (n * m) := by
      simp only [roughOneSlot_eq_coprime_indicator hz, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero]
    _ = _ := roughOne_mul hz n m

/-- The signed sum of literal rough words for one original slot. -/
def roughOrderWordSum (z y : ℝ) (j : Fin 3) (n : ℕ) : ℂ :=
  (((-1 : ℝ) ^ j.val * (Nat.choose 3 (j.val + 1) : ℝ) : ℝ) : ℂ) *
    ∑ ps ∈ factorTuples (2 * (j.val + 1)) n, roughTupleWeight z y (roles j.val) ps

/-- Both original group products are kept by the complete-product fibre.
The weight and the original logarithmic denominators occur once. -/
theorem projectedChartOrderMass_eq_sum_rough_order_words
    (K : ℕ) (b kappa width : ℝ) (N m : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) :
    let z := chartRoughness K j
    let R : Fin 2 → ℝ := fun i => (2 : ℝ) ^ j i
    labelledHeathBrownOrderMass 2 N R (projectedChartWeight K b kappa width N j) order m =
      ∑ t : Fin 2 → Fin (N + 1), if labelledProduct t = m then
        (chartWeight b kappa width N j t : ℂ) *
          ∏ i : Fin 2,
            roughOrderWordSum z ((2 * R i) ^ (1 / 3 : ℝ)) (order i) (t i).val /
              (Real.log (t i).val : ℂ)
        else 0 := by
  intro z R
  have hz : 0 ≤ z := by
    dsimp only [z]
    unfold chartRoughness roughChartCutoff chartXplus
    positivity
  unfold labelledHeathBrownOrderMass finiteProductMass
  apply Finset.sum_congr rfl
  intro t _
  by_cases hProduct : labelledProduct t = m
  · have hMask : (roughMask K j t : ℂ) = roughOneSlot z (t 0).val * roughOneSlot z (t 1).val := by
      simpa only [roughMask, labelledProduct, Fin.prod_univ_two] using
        cast_rough_indicator_mul_eq_roughOneSlot_mul hz (t 0).val (t 1).val
    have hWords (i : Fin 2) :
        roughOrderWordSum z ((2 * R i) ^ (1 / 3 : ℝ)) (order i) (t i).val =
          (heathBrownThreeTerm ((2 * R i) ^ (1 / 3 : ℝ)) (order i) (t i).val : ℂ) *
            roughOneSlot z (t i).val :=
      (heathBrownThreeTerm_mul_roughOneSlot_eq_sum_words hz _ _ _).symm
    simp only [if_pos hProduct, projectedChartWeight, Fin.prod_univ_two,
      Complex.ofReal_mul, Complex.ofReal_div]
    rw [hMask, hWords 0, hWords 1]
    ring
  · simp only [if_neg hProduct]

end
end ImbalancedChen.P3BActualSmoothProjectedOrderWords
