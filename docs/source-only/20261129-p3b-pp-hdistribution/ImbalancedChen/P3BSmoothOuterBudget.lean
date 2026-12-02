import ImbalancedChen.P3BSmoothOuterUpper
import ImbalancedChen.P3BSmoothOuterMass
import ImbalancedChen.RealUpperCountingAssembly
import Mathlib.Tactic

/-!
# Actual smooth-outer finite upper -> eventual quantitative bound

This is an actual mathematical reduction, not an unconditional signed PP
estimate. It consumes (i) the four literal arithmetic-strip budget,
(ii) physical density on the same attached Q and rho, and (iii) the
signed rank-two PP on the actual fixed smooth outer weight.

The original source mass uses unconditional PNT/Mertens. The sieve
ceiling and product-cutoff costs are discharged by already proved
normalization-growth lemmas. No sharp-W distribution assumption occurs.
-/

namespace ImbalancedChen.P3BSmoothOuterBudget

noncomputable section

open Filter
open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BSmoothOuter
open ImbalancedChen.P3BSmoothOuterMass
open ImbalancedChen.P3BLocalizedSmoothBoundary
open ImbalancedChen.P3BSmoothOuterUpper

/- The original actual upper proof with its density constant explicit.
This parameter is the coefficient of the same physical density sum; it
is independent of any modulus-support cap. It permits the separately
authorized Phase I budget without asserting its density or signed-mode
inputs. All policies, widths, coefficients and quantifier order remain
those of the original consumer. -/
theorem eventually_RealB_le_actual_smooth_budget_of_density_constant
    {densityConstant : ℝ} (hDensityConstant : 0 < densityConstant)
    {b kappa nu r epsilon width delta : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hsieve : nu * r < 1)
    (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (hepsilonR : epsilon ^ 2 ≤ r)
    (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - nu * r)
    (hdelta : 0 < delta)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop, Even N →
      (N : ℝ) ^ (nu * r) ≤ (cap N : ℝ))
    (hStrips : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i : Fin 4,
        ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) width i).card : ℝ)) ≤
        (delta / 2) * ((N : ℝ) / Real.log (N : ℝ)))
    (hDensity : ∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum
        (attachedUpperModuli nu r epsilon retain cap N)
        (attachedUpperCoefficient nu r epsilon retain cap N) ≤
          (densityConstant + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hPP : ∀ᶠ N : ℕ in atTop, Even N →
      |primeProductSignedError 2 N N
        (attachedUpperModuli nu r epsilon retain cap N)
        (attachedUpperCoefficient nu r epsilon retain cap N)
        (smoothPhysicalPairOuterRamp b N
          (manuscriptHalfProductCutoff kappa N) width)| ≤
            delta * singularNormalization N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        ((Real.log (1 / b) + delta) * (densityConstant + delta) +
          3 * delta) * singularNormalization N := by
  let J : ℝ := Real.log (1 / b)
  have hK : 0 < densityConstant := hDensityConstant
  have hMass : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ t ∈ labelledPrimeTuples 2 N,
        smoothPhysicalPairOuterRamp b N
          (manuscriptHalfProductCutoff kappa N) width t) ≤
            (J + delta) * ((N : ℝ) / Real.log (N : ℝ)) :=
    eventually_smoothPhysicalPairOuterRamp_mass_le_of_strips
      hb hb1 hkappa hwidth hdelta hStrips
  have hCapCost : ∀ᶠ N : ℕ in atTop,
      (Nat.ceil ((N : ℝ) ^ (nu * r)) : ℝ) ≤
        delta * singularNormalization N := by
    simpa only [one_mul, pow_zero, mul_one] using
      (eventually_ceil_powerLog_le_singularNormalization
        1 (nu * r) 0 (by norm_num) hsieve delta hdelta)
  have hCutoffCost : ∀ᶠ N : ℕ in atTop,
      manuscriptHalfProductCutoff kappa N + 1 ≤
        delta * singularNormalization N := by
    simpa only [manuscriptHalfProductCutoff, pow_zero, mul_one] using
      (eventually_powerLog_add_one_le_singularNormalization
        2 (1 - kappa) 0 (by linarith) delta hdelta)
  filter_upwards [hcap, hMass, hDensity, hPP, hCapCost, hCutoffCost,
    eventually_ge_atTop (2 : ℕ)] with N
    hcapN hMassN hDensityN hPPN hCapN hCutoffN hN
  intro hEven
  let M : ℝ := ∑ t ∈ labelledPrimeTuples 2 N,
    smoothPhysicalPairOuterRamp b N
      (manuscriptHalfProductCutoff kappa N) width t
  have hM : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro t ht
    exact (smoothPhysicalPairOuterRamp_bounds b N
      (manuscriptHalfProductCutoff kappa N) width t).1
  have hDensityScale : 0 ≤
      (densityConstant + delta) * (singularSeries N / Real.log (N : ℝ)) :=
    mul_nonneg (add_nonneg hK.le hdelta.le) (densityScale_pos hN).le
  have hMain :
      M * physicalDensitySum
        (attachedUpperModuli nu r epsilon retain cap N)
        (attachedUpperCoefficient nu r epsilon retain cap N) ≤
      ((J + delta) * (densityConstant + delta)) * singularNormalization N := by
    calc
      _ ≤ M * ((densityConstant + delta) *
          (singularSeries N / Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hDensityN hEven) hM
      _ ≤ ((J + delta) * ((N : ℝ) / Real.log (N : ℝ))) *
          ((densityConstant + delta) *
            (singularSeries N / Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right (hMassN hEven) hDensityScale
      _ = ((J + delta) * (densityConstant + delta)) *
          singularNormalization N := by
        calc
          _ = ((J + delta) * (densityConstant + delta)) *
            (((N : ℝ) / Real.log (N : ℝ)) *
              (singularSeries N / Real.log (N : ℝ))) := by ring
          _ = _ := by rw [sourceMassScale_mul_densityScale N]
  have hUpper := RealB_cast_le_actual_smooth_outer_density_add_PP
    hb hb1 hnu hN hepsilon hepsilonOne hepsilonR hwidth hgap retain cap
    (hcapN hEven)
  have hErr :
      primeProductSignedError 2 N N
        (attachedUpperModuli nu r epsilon retain cap N)
        (attachedUpperCoefficient nu r epsilon retain cap N)
        (smoothPhysicalPairOuterRamp b N
          (manuscriptHalfProductCutoff kappa N) width) ≤
        delta * singularNormalization N :=
    (le_abs_self _).trans (hPPN hEven)
  calc
    (RealB b N : ℝ) ≤
        M * physicalDensitySum
          (attachedUpperModuli nu r epsilon retain cap N)
          (attachedUpperCoefficient nu r epsilon retain cap N) +
          primeProductSignedError 2 N N
            (attachedUpperModuli nu r epsilon retain cap N)
            (attachedUpperCoefficient nu r epsilon retain cap N)
            (smoothPhysicalPairOuterRamp b N
              (manuscriptHalfProductCutoff kappa N) width) +
          (Nat.ceil ((N : ℝ) ^ (nu * r)) : ℝ) +
          (manuscriptHalfProductCutoff kappa N + 1) := hUpper
    _ ≤ ((J + delta) * (densityConstant + delta)) * singularNormalization N +
        delta * singularNormalization N +
        delta * singularNormalization N +
        delta * singularNormalization N := by
          exact add_le_add
            (add_le_add (add_le_add hMain hErr) hCapN) hCutoffN
    _ = ((Real.log (1 / b) + delta) * (densityConstant + delta) +
          3 * delta) * singularNormalization N := by dsimp [J]; ring

/-- Original frozen-currentK statement, preserved as an instance of
the same density-constant proof. -/
theorem eventually_RealB_le_actual_smooth_budget_of_analytic_inputs
    {b kappa nu r epsilon width delta : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hsieve : nu * r < 1)
    (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (hepsilonR : epsilon ^ 2 ≤ r)
    (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - nu * r)
    (hdelta : 0 < delta)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop, Even N →
      (N : ℝ) ^ (nu * r) ≤ (cap N : ℝ))
    (hStrips : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i : Fin 4,
        ((localizedPhysicalStrip b N
          (manuscriptHalfProductCutoff kappa N) width i).card : ℝ)) ≤
        (delta / 2) * ((N : ℝ) / Real.log (N : ℝ)))
    (hDensity : ∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum
        (attachedUpperModuli nu r epsilon retain cap N)
        (attachedUpperCoefficient nu r epsilon retain cap N) ≤
          (currentK + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hPP : ∀ᶠ N : ℕ in atTop, Even N →
      |primeProductSignedError 2 N N
        (attachedUpperModuli nu r epsilon retain cap N)
        (attachedUpperCoefficient nu r epsilon retain cap N)
        (smoothPhysicalPairOuterRamp b N
          (manuscriptHalfProductCutoff kappa N) width)| ≤
            delta * singularNormalization N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        ((Real.log (1 / b) + delta) * (currentK + delta) +
          3 * delta) * singularNormalization N := by
  exact eventually_RealB_le_actual_smooth_budget_of_density_constant (densityConstant := currentK)
    (by norm_num [currentK]) hb hb1 hkappa hnu hsieve hepsilon hepsilonOne hepsilonR hwidth hgap hdelta retain cap hcap hStrips hDensity hPP

end
end ImbalancedChen.P3BSmoothOuterBudget

#print axioms ImbalancedChen.P3BSmoothOuterBudget.eventually_RealB_le_actual_smooth_budget_of_analytic_inputs


#print axioms ImbalancedChen.P3BSmoothOuterBudget.eventually_RealB_le_actual_smooth_budget_of_density_constant
