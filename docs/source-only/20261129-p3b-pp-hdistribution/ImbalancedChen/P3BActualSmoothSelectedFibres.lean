import ImbalancedChen.P3BBoundedDivisorFibres
import ImbalancedChen.P3BActualSmoothBlockOrders
import ImbalancedChen.P3BActualHBSelectedOccurrence

/-!
# Fixed selected factors in the actual block-pair coefficient

Each of the two selected occurrences remains separate from its original
group's complementary product. The smooth factor and the two logarithms
are evaluated at the reconstructed group products.
-/

namespace ImbalancedChen.P3BActualSmoothSelectedFibres

noncomputable section
open scoped BigOperators Pointwise
open Part3
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff P3BActualSmoothBlockOrders
open P3BActualHBSelectedOccurrence P3BBoundedDivisorFibres

def selectedBlockContribution (z y : ℝ) (order : Fin 3) (row : List Block)
    (hlen : row.length = 2 * (order.val + 1)) (i : Fin row.length)
    (n : ℕ) (d : ℕ × ℕ) : ℂ :=
  let r := (roles order.val)[i.val]'(by rw [roles_length, ← hlen]; exact i.isLt)
  let c := ((occurrenceFactors z y (roles order.val) row).eraseIdx i.val).prod
  (((-1 : ℝ) ^ order.val * (Nat.choose 3 (order.val + 1) : ℝ) : ℝ) : ℂ) *
    (blockValue z y r (row[i.val]'i.isLt) d.1 * c d.2) / (Real.log n : ℂ)

private theorem sum_selectedBlockContribution (z y : ℝ) (order : Fin 3) (row : List Block)
    (hlen : row.length = 2 * (order.val + 1)) (i : Fin row.length) (n : ℕ) :
    (∑ d ∈ n.divisorsAntidiagonal, selectedBlockContribution z y order row hlen i n d) =
      (((-1 : ℝ) ^ order.val * (Nat.choose 3 (order.val + 1) : ℝ) : ℝ) : ℂ) *
        blockCoefficient z y order.val n row / (Real.log n : ℂ) := by
  rw [blockCoefficient_eq_selectedOccurrence z y order.val n row hlen i.isLt,
    Finset.mul_sum, Finset.sum_div]
  rfl

/-- An exact two-pair carrier, with the original cap in each group.
This reindexing works for any two selected positions, including the
long slots of an active no-medium pair. -/
theorem blockPairMass_eq_selected_fibres
    (K : ℕ) (b kappa width : ℝ) (N m : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block)
    (h₀ : pair.1.length = 2 * ((order 0).val + 1))
    (h₁ : pair.2.length = 2 * ((order 1).val + 1))
    (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length) :
    let z := chartRoughness K j
    let y (i : Fin 2) := (2 * (2 : ℝ) ^ j i) ^ (1 / 3 : ℝ)
    blockPairMass K b kappa width N j order pair m =
      ∑ d₀ ∈ factorPairBank N, ∑ d₁ ∈ factorPairBank N,
        if d₀.1 * d₀.2 * (d₁.1 * d₁.2) = m then
          (chartWeight b kappa width N j ![groupProduct N d₀, groupProduct N d₁] : ℂ) *
            (selectedBlockContribution z (y 0) (order 0) pair.1 h₀ i₀ (d₀.1 * d₀.2) d₀ *
              selectedBlockContribution z (y 1) (order 1) pair.2 h₁ i₁ (d₁.1 * d₁.2) d₁)
        else 0 := by
  classical
  intro z y
  let W (n₀ n₁ : Fin (N + 1)) (d₀ d₁ : ℕ × ℕ) : ℂ :=
    if n₀.val * n₁.val = m then
      (chartWeight b kappa width N j ![n₀, n₁] : ℂ) *
        (selectedBlockContribution z (y 0) (order 0) pair.1 h₀ i₀ n₀.val d₀ *
          selectedBlockContribution z (y 1) (order 1) pair.2 h₁ i₁ n₁.val d₁)
    else 0
  let F (n₀ n₁ : Fin (N + 1)) :=
    ∑ d₀ ∈ n₀.val.divisorsAntidiagonal, ∑ d₁ ∈ n₁.val.divisorsAntidiagonal, W n₀ n₁ d₀ d₁
  have hRow (t : Fin 2 → Fin (N + 1)) :
      (if labelledProduct t = m then blockPairWeight K b kappa width N j order pair t else 0) =
        F (t 0) (t 1) := by
    have ht : ![t 0, t 1] = t := by funext i; fin_cases i <;> rfl
    simp only [F, W, ht, labelledProduct, Fin.prod_univ_two]
    split_ifs with h
    · change (chartWeight b kappa width N j t : ℂ) *
          (((((-1 : ℝ) ^ (order 0).val * (Nat.choose 3 ((order 0).val + 1) : ℝ) : ℝ) : ℂ) *
              blockCoefficient z (y 0) (order 0).val (t 0).val pair.1 / (Real.log (t 0).val : ℂ)) *
            ((((-1 : ℝ) ^ (order 1).val * (Nat.choose 3 ((order 1).val + 1) : ℝ) : ℝ) : ℂ) *
              blockCoefficient z (y 1) (order 1).val (t 1).val pair.2 / (Real.log (t 1).val : ℂ))) = _
      rw [← sum_selectedBlockContribution z (y 0) (order 0) pair.1 h₀ i₀ (t 0).val,
        ← sum_selectedBlockContribution z (y 1) (order 1) pair.2 h₁ i₁ (t 1).val]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    · simp only [Finset.sum_const_zero]
  unfold blockPairMass finiteProductMass
  simp only [hRow]
  have hPairs :
      (∑ t : Fin 2 → Fin (N + 1), F (t 0) (t 1)) =
        ∑ p : Fin (N + 1) × Fin (N + 1), F p.1 p.2 :=
    Fintype.sum_equiv (finTwoArrowEquiv (Fin (N + 1)))
      (fun t => F (t 0) (t 1)) (fun p => F p.1 p.2) (fun _ => rfl)
  rw [hPairs, ← Finset.univ_product_univ, Finset.sum_product]
  rw [show (∑ n₀ : Fin (N + 1), ∑ n₁ : Fin (N + 1), F n₀ n₁) =
    ∑ d₀ ∈ factorPairBank N, ∑ d₁ ∈ factorPairBank N,
      W (groupProduct N d₀) (groupProduct N d₁) d₀ d₁ from sum_two_boundedDivisorFibres N W]
  apply Finset.sum_congr rfl
  intro d₀ hd₀
  apply Finset.sum_congr rfl
  intro d₁ hd₁
  simp only [W, groupProduct_val hd₀, groupProduct_val hd₁]

end
end ImbalancedChen.P3BActualSmoothSelectedFibres
