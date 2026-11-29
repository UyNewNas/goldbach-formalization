import ImbalancedChen.P3BSmoothOuterBudget
import ImbalancedChen.P3BThreeStripReduction
import Mathlib.Tactic

/-!
# Mainline B: exact conditional hUpper from original smooth outer suppliers

The original smooth outer V and its width are fixed as a function of
the common precision delta before N grows. The actual attached Q, rho,
policy and cap are held identical across the density and signed PP.
There is no direct sharp-W signed PP hypothesis.

The only missing analytical suppliers are the four original physical
boundary-strip cardinalities, the actual density bound, and the smooth
signed PP distribution bound. The fixed cap input must also be certified
by the actual P1/P4A policy realization.

This is conditional on those explicit inputs, not a completed hUpper.
-/

namespace ImbalancedChen.P3BSmoothOuterTerminal

noncomputable section

open Filter
open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BSmoothOuterBudget
open ImbalancedChen.P3BThreeStripReduction
open ImbalancedChen.P3BLocalizedSmoothBoundary

/-- The real-exponent hUpper statement, reduced to the original
licensed smooth weights, four genuine boundary strips and the real
same-coefficient analytic density / signed prime-product estimates.

Every family parameter is chosen at the same delta before the eventual
N threshold, with unchanged order of limits. -/
theorem eventually_RealB_le_currentK_log_of_actual_smooth_suppliers
    {b kappa nu r : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hsieve : nu * r < 1)
    (epsilon width : ℝ → ℝ)
    (retain : ℝ → ℕ → List ℕ → Bool)
    (cap : ℝ → ℕ → ℕ)
    (hepsilon : ∀ delta : ℝ, 0 < delta →
      0 < epsilon delta ∧ epsilon delta ≤ 1 ∧ (epsilon delta) ^ 2 ≤ r)
    (hwidth : ∀ delta : ℝ, 0 < delta →
      0 < width delta ∧
        2 * width delta ≤ baseline b kappa - nu * r)
    (hcap : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      (N : ℝ) ^ (nu * r) ≤ (cap delta N : ℝ))
    (hThreeStrips : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (2 : Fin 4),
        ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) (width delta) i).card : ℝ)) ≤
        (delta / 4) * ((N : ℝ) / Real.log (N : ℝ)))
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum
        (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
        (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N) ≤
          (currentK + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hPP : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      |primeProductSignedError 2 N N
        (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
        (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N)
        (smoothPhysicalPairOuterRamp b N
          (manuscriptHalfProductCutoff kappa N) (width delta))| ≤
            delta * singularNormalization N) :
    ∀ tolerance : ℝ, 0 < tolerance →
      ∀ᶠ N : ℕ in atTop, Even N →
        (RealB b N : ℝ) ≤
          (currentK * Real.log (1 / b) + tolerance) *
            singularNormalization N := by
  intro tolerance htolerance
  let J : ℝ := Real.log (1 / b)
  have hJ : 0 < J := by
    dsimp [J]
    apply Real.log_pos
    exact (one_lt_div hb).mpr hb1
  have hK : 0 < currentK := by norm_num [currentK]
  let budgetDenominator : ℝ := currentK + J + 5
  have hden : 0 < budgetDenominator := by
    dsimp [budgetDenominator]
    linarith
  let delta : ℝ := min 1 (tolerance / budgetDenominator)
  have hdelta : 0 < delta :=
    lt_min zero_lt_one (div_pos htolerance hden)
  have hdeltaOne : delta ≤ 1 := min_le_left _ _
  have hdeltaBudget : delta * budgetDenominator ≤ tolerance :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hcoefficient :
      (J + delta) * (currentK + delta) + 3 * delta ≤
        currentK * J + tolerance := by
    have hsquare : delta * delta ≤ delta := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hdeltaOne hdelta.le
    dsimp [budgetDenominator] at hdeltaBudget
    nlinarith only [hsquare, hdeltaBudget]
  obtain ⟨hEP, hEone, hER⟩ := hepsilon delta hdelta
  obtain ⟨hWpos, hWgap⟩ := hwidth delta hdelta
  have hStep : ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        ((J + delta) * (currentK + delta) + 3 * delta) *
          singularNormalization N := by
    simpa only [J] using
      (eventually_RealB_le_actual_smooth_budget_of_analytic_inputs
        (b := b) (kappa := kappa) (nu := nu) (r := r)
        (epsilon := epsilon delta) (width := width delta) (delta := delta)
        hb hb1 hkappa hnu hsieve
        hEP hEone hER hWpos hWgap hdelta
        (retain delta) (cap delta)
        (hcap delta hdelta)
        (eventually_four_strips_le_of_three_strips hkappa hdelta
          (hThreeStrips delta hdelta))
        (hDensity delta hdelta) (hPP delta hdelta))
  filter_upwards [hStep, eventually_singularNormalization_pos] with
    N hStepN hPos
  intro hEven
  have hfinal := (hStepN hEven).trans
    (mul_le_mul_of_nonneg_right hcoefficient hPos.le)
  simpa only [J] using hfinal

end

end ImbalancedChen.P3BSmoothOuterTerminal

#print axioms ImbalancedChen.P3BSmoothOuterTerminal.eventually_RealB_le_currentK_log_of_actual_smooth_suppliers

