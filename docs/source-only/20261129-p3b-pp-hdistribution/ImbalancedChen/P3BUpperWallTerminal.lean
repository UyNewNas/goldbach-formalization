import ImbalancedChen.P3BOneWallReduction
import ImbalancedChen.P3BSmoothOuterBudget
import ImbalancedChen.P3BThreeStripReduction
import Mathlib.Tactic

/-!
# Mainline B terminal with only the localized upper-product wall open

For each final accuracy, the already-proved order and badness wall
budgets provide a positive admissible width ceiling. The analytic
supplier may choose one still smaller fixed width, but the wall-3
estimate and signed smooth prime-product estimate must use exactly that
same width and the same attached Q/rho. The actual density is unchanged.

This is a conditional terminal interface. Its remaining suppliers are
explicit and no unconditional hUpper is asserted here.
-/

namespace ImbalancedChen.P3BUpperWallTerminal

noncomputable section

open Filter
open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BLocalizedSmoothBoundary
open ImbalancedChen.P3BOneWallReduction
open ImbalancedChen.P3BThreeStripReduction
open ImbalancedChen.P3BSmoothOuterBudget

/-- Exact hUpper reduced to:
(1) one localized physical upper-product wall,
(2) same-width, same-attached signed smooth PP,
(3) P4A physical density and certified cap.

The supplier receives an arbitrary positive width ceiling, so the chosen
width is compatible with the already-proved order/badness wall budgets
and the physical roughness gap before N grows. -/
/- The original actual upper proof with its density constant explicit.
This parameter is the coefficient of the same physical density sum; it
is independent of any modulus-support cap. It permits the separately
authorized Phase I budget without asserting its density or signed-mode
inputs. All policies, widths, coefficients and quantifier order remain
those of the original consumer. -/
theorem eventually_RealB_le_densityConstant_log_of_actual_smooth_upperWall_suppliers
    {densityConstant : ℝ} (hDensityConstant : 0 < densityConstant)
    {b kappa nu r : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hr : 0 < r)
    (hsieve : nu * r < 1)
    (hbelow : nu * r < baseline b kappa)
    (epsilon : ℝ → ℝ)
    (retain : ℝ → ℕ → List ℕ → Bool)
    (cap : ℝ → ℕ → ℕ)
    (hepsilon : ∀ delta : ℝ, 0 < delta →
      0 < epsilon delta ∧ epsilon delta ≤ 1 ∧ (epsilon delta) ^ 2 ≤ r)
    (hcap : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      (N : ℝ) ^ (nu * r) ≤ (cap delta N : ℝ))
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum
        (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
        (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N) ≤
          (densityConstant + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hSmooth : ∀ delta : ℝ, 0 < delta →
      ∀ omegaMax : ℝ, 0 < omegaMax →
        ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
          (∀ᶠ N : ℕ in atTop, Even N →
            ((localizedPhysicalStrip b N
              (manuscriptHalfProductCutoff kappa N) omega (3 : Fin 4)).card : ℝ) ≤
                (delta / 12) * ((N : ℝ) / Real.log (N : ℝ))) ∧
          (∀ᶠ N : ℕ in atTop, Even N →
            |primeProductSignedError 2 N N
              (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
              (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N)
              (smoothPhysicalPairOuterRamp b N
                (manuscriptHalfProductCutoff kappa N) omega)| ≤
                  delta * singularNormalization N)) :
    ∀ tolerance : ℝ, 0 < tolerance →
      ∀ᶠ N : ℕ in atTop, Even N →
        (RealB b N : ℝ) ≤
          (densityConstant * Real.log (1 / b) + tolerance) *
            singularNormalization N := by
  intro tolerance htolerance
  let J : ℝ := Real.log (1 / b)
  have hJ : 0 < J := by
    dsimp [J]
    apply Real.log_pos
    exact (one_lt_div hb).mpr hb1
  have hK : 0 < densityConstant := hDensityConstant
  let budgetDenominator : ℝ := densityConstant + J + 5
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
      (J + delta) * (densityConstant + delta) + 3 * delta ≤
        densityConstant * J + tolerance := by
    have hsquare : delta * delta ≤ delta := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hdeltaOne hdelta.le
    dsimp [budgetDenominator] at hdeltaBudget
    nlinarith only [hsquare, hdeltaBudget]
  have htheta : 0 < nu * r := mul_pos hnu hr
  obtain ⟨wallMax, hWallMax, hWallBudget⟩ :=
    exists_uniform_three_wall_budget_of_upper_wall
      hb hb1 htheta hbelow delta hdelta
  have hGeo : 0 < (baseline b kappa - nu * r) / 4 :=
    div_pos (sub_pos.mpr hbelow) (by norm_num)
  let omegaMax : ℝ := min wallMax ((baseline b kappa - nu * r) / 4)
  have hOmegaMax : 0 < omegaMax := by
    dsimp [omegaMax]
    exact lt_min hWallMax hGeo
  obtain ⟨omega, homega, homegaMax, hUpperWall, hPP⟩ :=
    hSmooth delta hdelta omegaMax hOmegaMax
  have homegaWall : omega ≤ wallMax :=
    homegaMax.trans (min_le_left _ _)
  have homegaGeo : omega ≤ (baseline b kappa - nu * r) / 4 :=
    homegaMax.trans (min_le_right _ _)
  have hWidthGap : 2 * omega ≤ baseline b kappa - nu * r := by
    linarith only [homegaGeo, sub_pos.mpr hbelow]
  have hThree := hWallBudget omega homega homegaWall hUpperWall
  have hFour := eventually_four_strips_le_of_three_strips
    hkappa hdelta hThree
  obtain ⟨hEP, hEone, hER⟩ := hepsilon delta hdelta
  have hStep : ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        ((J + delta) * (densityConstant + delta) + 3 * delta) *
          singularNormalization N := by
    simpa only [J] using
      (eventually_RealB_le_actual_smooth_budget_of_density_constant (densityConstant := densityConstant) hDensityConstant
        (b := b) (kappa := kappa) (nu := nu) (r := r)
        (epsilon := epsilon delta) (width := omega) (delta := delta)
        hb hb1 hkappa hnu hsieve
        hEP hEone hER homega hWidthGap hdelta
        (retain delta) (cap delta)
        (hcap delta hdelta) hFour
        (hDensity delta hdelta) hPP)
  filter_upwards [hStep, eventually_singularNormalization_pos] with
    N hStepN hPos
  intro hEven
  have hfinal := (hStepN hEven).trans
    (mul_le_mul_of_nonneg_right hcoefficient hPos.le)
  simpa only [J] using hfinal

/-- Original frozen-currentK statement, preserved as an instance of
the same density-constant proof. -/
theorem eventually_RealB_le_currentK_log_of_actual_smooth_upperWall_suppliers
    {b kappa nu r : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hr : 0 < r)
    (hsieve : nu * r < 1)
    (hbelow : nu * r < baseline b kappa)
    (epsilon : ℝ → ℝ)
    (retain : ℝ → ℕ → List ℕ → Bool)
    (cap : ℝ → ℕ → ℕ)
    (hepsilon : ∀ delta : ℝ, 0 < delta →
      0 < epsilon delta ∧ epsilon delta ≤ 1 ∧ (epsilon delta) ^ 2 ≤ r)
    (hcap : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      (N : ℝ) ^ (nu * r) ≤ (cap delta N : ℝ))
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum
        (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
        (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N) ≤
          (currentK + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hSmooth : ∀ delta : ℝ, 0 < delta →
      ∀ omegaMax : ℝ, 0 < omegaMax →
        ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
          (∀ᶠ N : ℕ in atTop, Even N →
            ((localizedPhysicalStrip b N
              (manuscriptHalfProductCutoff kappa N) omega (3 : Fin 4)).card : ℝ) ≤
                (delta / 12) * ((N : ℝ) / Real.log (N : ℝ))) ∧
          (∀ᶠ N : ℕ in atTop, Even N →
            |primeProductSignedError 2 N N
              (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
              (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N)
              (smoothPhysicalPairOuterRamp b N
                (manuscriptHalfProductCutoff kappa N) omega)| ≤
                  delta * singularNormalization N)) :
    ∀ tolerance : ℝ, 0 < tolerance →
      ∀ᶠ N : ℕ in atTop, Even N →
        (RealB b N : ℝ) ≤
          (currentK * Real.log (1 / b) + tolerance) *
            singularNormalization N := by
  exact eventually_RealB_le_densityConstant_log_of_actual_smooth_upperWall_suppliers (densityConstant := currentK)
    (by norm_num [currentK]) hb hb1 hkappa hnu hr hsieve hbelow epsilon retain cap hepsilon hcap hDensity hSmooth

end
end ImbalancedChen.P3BUpperWallTerminal

#print axioms ImbalancedChen.P3BUpperWallTerminal.eventually_RealB_le_currentK_log_of_actual_smooth_upperWall_suppliers

#print axioms ImbalancedChen.P3BUpperWallTerminal.eventually_RealB_le_densityConstant_log_of_actual_smooth_upperWall_suppliers
