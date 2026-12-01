import ImbalancedChen.P3BActualSmoothFourierInsertion
import ImbalancedChen.P3BActualHBSelectedOccurrence

/-! Exact selected and complementary coefficients for separated modes.
Each original ordered group retains its own Mellin frequency. -/

namespace ImbalancedChen.P3BActualModeSelectedFibres

noncomputable section
open Finset Part3
open scoped BigOperators
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open P3BActualHBSelectedOccurrence P3BActualSmoothRoughCutoff
open P3BActualSmoothFourierInsertion P3BBoundedDivisorFibres

def selectedArithmeticContribution (z y : ℝ) (order : Fin 3) (row : List Block)
    (hlen : row.length = 2 * (order.val + 1)) (i : Fin row.length) (d : ℕ × ℕ) : ℂ :=
  let r := (roles order.val)[i.val]'(by rw [roles_length, ← hlen]; exact i.isLt)
  let c := ((occurrenceFactors z y (roles order.val) row).eraseIdx i.val).prod
  orderScalar order * (blockValue z y r (row[i.val]'i.isLt) d.1 * c d.2)

private theorem sum_selectedArithmeticContribution (z y : ℝ) (order : Fin 3) (row : List Block)
    (hlen : row.length = 2 * (order.val + 1)) (i : Fin row.length) (n : ℕ) :
    (∑ d ∈ n.divisorsAntidiagonal, selectedArithmeticContribution z y order row hlen i d) =
      orderScalar order * blockCoefficient z y order.val n row := by
  rw [blockCoefficient_eq_selectedOccurrence z y order.val n row hlen i.isLt, mul_sum]
  rfl

def factorPairMellin (xi : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (d : ℕ × ℕ) : ℂ :=
  (d.1 : ℂ)^(Complex.I * (modeFrequency xi i : ℂ)) *
    (d.2 : ℂ)^(Complex.I * (modeFrequency xi i : ℂ))

theorem modeBlockMass_eq_selected_fibres
    (K N m : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
    (h₀ : pair.1.length = 2 * ((order 0).val + 1))
    (h₁ : pair.2.length = 2 * ((order 1).val + 1))
    (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length) (xi : EuclideanSpace ℝ (Fin 2)) :
    let z := chartRoughness K j
    let y (i : Fin 2) := (2 * (2 : ℝ)^j i)^(1 / 3 : ℝ)
    modeBlockMass K N j order pair xi m =
      ∑ d₀ ∈ factorPairBank N, ∑ d₁ ∈ factorPairBank N,
        if d₀.1 * d₀.2 * (d₁.1 * d₁.2) = m then
          centerPhase j xi *
            ((selectedArithmeticContribution z (y 0) (order 0) pair.1 h₀ i₀ d₀ * factorPairMellin xi 0 d₀) *
              (selectedArithmeticContribution z (y 1) (order 1) pair.2 h₁ i₁ d₁ * factorPairMellin xi 1 d₁))
        else 0 := by
  classical
  intro z y
  let A₀ := selectedArithmeticContribution z (y 0) (order 0) pair.1 h₀ i₀
  let A₁ := selectedArithmeticContribution z (y 1) (order 1) pair.2 h₁ i₁
  let W (n₀ n₁ : Fin (N + 1)) (d₀ d₁ : ℕ × ℕ) : ℂ :=
    if n₀.val * n₁.val = m then (A₀ d₀ * A₁ d₁) * modePhase j ![n₀, n₁] xi else 0
  let F (n₀ n₁ : Fin (N + 1)) :=
    ∑ d₀ ∈ n₀.val.divisorsAntidiagonal, ∑ d₁ ∈ n₁.val.divisorsAntidiagonal, W n₀ n₁ d₀ d₁
  have hRow (t : Fin 2 → Fin (N + 1)) :
      (if labelledProduct t = m then blockPairArithmeticWeight K N j order pair t * modePhase j t xi else 0) =
        F (t 0) (t 1) := by
    have ht : ![t 0, t 1] = t := by funext i; fin_cases i <;> rfl
    simp only [F, W, ht, labelledProduct, Fin.prod_univ_two]
    split_ifs
    · change ((orderScalar (order 0) * blockCoefficient z (y 0) (order 0).val (t 0).val pair.1) *
          (orderScalar (order 1) * blockCoefficient z (y 1) (order 1).val (t 1).val pair.2)) *
            modePhase j t xi = _
      rw [← sum_selectedArithmeticContribution z (y 0) (order 0) pair.1 h₀ i₀ (t 0).val,
        ← sum_selectedArithmeticContribution z (y 1) (order 1) pair.2 h₁ i₁ (t 1).val]
      dsimp only [A₀, A₁]
      simp only [sum_mul, mul_sum]
      exact sum_comm
    · simp only [sum_const_zero]
  unfold modeBlockMass finiteProductMass
  simp only [hRow]
  have hPairs : (∑ t : Fin 2 → Fin (N + 1), F (t 0) (t 1)) =
      ∑ p : Fin (N + 1) × Fin (N + 1), F p.1 p.2 :=
    Fintype.sum_equiv (finTwoArrowEquiv (Fin (N + 1)))
      (fun t => F (t 0) (t 1)) (fun p => F p.1 p.2) (fun _ => rfl)
  rw [hPairs, ← univ_product_univ, sum_product]
  rw [show (∑ n₀ : Fin (N + 1), ∑ n₁ : Fin (N + 1), F n₀ n₁) =
    ∑ d₀ ∈ factorPairBank N, ∑ d₁ ∈ factorPairBank N,
      W (groupProduct N d₀) (groupProduct N d₁) d₀ d₁ from sum_two_boundedDivisorFibres N W]
  apply sum_congr rfl
  intro d₀ hd₀
  apply sum_congr rfl
  intro d₁ hd₁
  simp only [W, groupProduct_val hd₀, groupProduct_val hd₁]
  split_ifs
  · rw [modePhase_at_factorPairs N j hd₀ hd₁ xi]
    dsimp only [factorPairMellin, A₀, A₁]
    ring
  · rfl

end
end ImbalancedChen.P3BActualModeSelectedFibres
