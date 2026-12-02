import ImbalancedChen.P3BActualSmoothProjectedBudget
import ImbalancedChen.P3BWallPaidTerminal

/-!
# The upper terminal with the projected-order arithmetic supplier

The physical strip budgets and projected proper-power losses are paid
inside the composition. The density, modulus support and chart-order
inputs use one attached retention and cap for each precision.
-/

namespace ImbalancedChen.P3BProjectedUpperTerminal

noncomputable section
open Filter
open Part3 Part3.ProperPowerChartSum P4B P4BOuterRampRoughness
open P3BActualSmoothProjectedCharts P3BActualSmoothProjectedBudget P3BWallPaidTerminal

/-- The P4B upper bound from the literal projected rank-two order estimates
and the actual density and cap on the same attached policy. -/
/- The original actual upper proof with its density constant explicit.
This parameter is the coefficient of the same physical density sum; it
is independent of any modulus-support cap. It permits the separately
authorized Phase I budget without asserting its density or signed-mode
inputs. All policies, widths, coefficients and quantifier order remain
those of the original consumer. -/
theorem eventually_RealB_le_densityConstant_log_of_actual_projectedOrders
    {densityConstant : ℝ} (hDensityConstant : 0 < densityConstant)
    {b kappa nu r K theta : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hr : 0 < r) (hsieve : nu * r < 1)
    (hbelow : nu * r < baseline b kappa)
    (hK : 0 < K) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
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
    (hActive : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      ∀ q ∈ attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N,
        attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N q ≠ 0 →
          (q : ℝ) ≤ K * (N : ℝ) ^ theta)
    (hCells : ∀ delta : ℝ, 0 < delta → ∀ omegaMax : ℝ, 0 < omegaMax →
      ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Even N →
          let X : ℝ := Real.exp omega * (N : ℝ)
          let B := Finset.Icc 1 (Nat.ceil X)
          let Q := attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N
          let rho := attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N
          ∀ j ∈ originalChartBank 2 X, ∀ order : Fin 2 → Fin 3,
            ‖finiteProductSignedError B Q N (fun q => (rho q : ℂ))
                (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
                  (projectedChartWeight 2 b kappa omega N j) order)‖ ≤
              C * (N : ℝ) / Real.log (N : ℝ) ^ (5 : ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N := by
  apply eventually_RealB_le_densityConstant_log_of_actual_smooth_logCube (densityConstant := densityConstant) hDensityConstant
    hb hb1 hkappa hnu hr hsieve hbelow epsilon retain cap hepsilon hcap hDensity
  intro delta hdelta omegaMax hOmegaMax
  have hBaseline : 0 < baseline b kappa := (mul_pos hnu hr).trans hbelow
  let a := baseline b kappa / 2
  have ha : 0 < a := half_pos hBaseline
  let ceiling := min omegaMax (a / 2)
  have hCeiling : 0 < ceiling := lt_min hOmegaMax (half_pos ha)
  obtain ⟨omega, hwidth, hwidthMax, C, hC, hOrders⟩ :=
    hCells delta hdelta ceiling hCeiling
  have hSmall : omega ≤ a / 2 := hwidthMax.trans (min_le_right _ _)
  have hgap : 2 * omega ≤ baseline b kappa - a := by
    dsimp only [a] at hSmall ⊢
    linarith only [hSmall]
  exact ⟨omega, hwidth, hwidthMax.trans (min_le_left _ _),
    eventually_actual_smooth_signedPP_logCube_of_projectedOrders 2
      hb ha hwidth hgap hK htheta0 htheta1 hC
      (retain delta) (cap delta) (hActive delta hdelta) hOrders⟩

/-- Original frozen-currentK statement, preserved as an instance of
the same density-constant proof. -/
theorem eventually_RealB_le_currentK_log_of_actual_projectedOrders
    {b kappa nu r K theta : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hr : 0 < r) (hsieve : nu * r < 1)
    (hbelow : nu * r < baseline b kappa)
    (hK : 0 < K) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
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
    (hActive : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      ∀ q ∈ attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N,
        attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N q ≠ 0 →
          (q : ℝ) ≤ K * (N : ℝ) ^ theta)
    (hCells : ∀ delta : ℝ, 0 < delta → ∀ omegaMax : ℝ, 0 < omegaMax →
      ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Even N →
          let X : ℝ := Real.exp omega * (N : ℝ)
          let B := Finset.Icc 1 (Nat.ceil X)
          let Q := attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N
          let rho := attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N
          ∀ j ∈ originalChartBank 2 X, ∀ order : Fin 2 → Fin 3,
            ‖finiteProductSignedError B Q N (fun q => (rho q : ℂ))
                (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
                  (projectedChartWeight 2 b kappa omega N j) order)‖ ≤
              C * (N : ℝ) / Real.log (N : ℝ) ^ (5 : ℕ)) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤
        (currentK * Real.log (1 / b) + tolerance) * singularNormalization N := by
  exact eventually_RealB_le_densityConstant_log_of_actual_projectedOrders (densityConstant := currentK)
    (by norm_num [currentK]) hb hb1 hkappa hnu hr hsieve hbelow hK htheta0 htheta1 epsilon retain cap hepsilon hcap hDensity hActive hCells

end
end ImbalancedChen.P3BProjectedUpperTerminal

#print axioms ImbalancedChen.P3BProjectedUpperTerminal.eventually_RealB_le_densityConstant_log_of_actual_projectedOrders
