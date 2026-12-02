import ImbalancedChen.P3BActualRetainedModeUpperTerminal

/- Verification-only exact Phase I instance. Its actual hDensity and hModes
remain hypotheses; this is not a proof of either input or the counting root. -/

namespace ImbalancedChen.P3BActualRetainedModeUpperTerminal

noncomputable section
open Filter Part3 Part3.ProperPowerChartSum P4B P4BOuterRampRoughness
open scoped Topology
open P3BActualAttachedCoarseCap P3BActualRetainedModeChartBudget P3BProjectedUpperTerminal
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion P3BActualSmoothCarrierWidening

theorem phaseI_threeQuarters_K0_actual_upper_instance
    {kappa : ℝ} (hkappa : 0 < kappa)
    (hbelow : thirdPrefixRho < baseline (3 / 4 : ℝ) kappa)
    (e h epsilon : ℝ → ℝ) (m : ℝ → ℕ)
    (hParameters : ∀ delta : ℝ, 0 < delta →
      0 ≤ e delta ∧ e delta ≤ 1 / 384 ∧ 0 < epsilon delta ∧ epsilon delta ≤ e delta)
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let retain := fun P => actualExtendedThirdCompactUpperPolicy (e delta) (h delta) (m delta) P false
      physicalDensitySum (attachedUpperModuli 1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N)
        (attachedUpperCoefficient 1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N) ≤
          ((67619 / 10000 : ℝ) + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hModes : ∀ delta : ℝ, 0 < delta → ∀ omegaMax : ℝ, 0 < omegaMax →
      ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, Even N →
          let retain := fun P => actualExtendedThirdCompactUpperPolicy (e delta) (h delta) (m delta) P false
          let Q := activeModuli (e delta) (h delta) (epsilon delta) (m delta) N roughPrimeCap
          let rho := attachedUpperCoefficient 1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N
          ∀ j ∈ originalChartBank 2 (Real.exp omega * (N : ℝ)), ∀ order : Fin 2 → Fin 3,
            ∀ pair ∈ blockPairBank N order,
              (∃ t, blockPairWeight 2 (3 / 4 : ℝ) kappa omega N j order pair t ≠ 0) →
              ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
              ‖finiteProductSignedError (widenedCarrier omega N) Q N (fun q => (rho q : ℂ))
                (modeBlockMass 2 N j order pair xi)‖ ≤ D * (N : ℝ) / Real.log (N : ℝ)^17) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB (3 / 4 : ℝ) N : ℝ) ≤ ((67619 / 10000 : ℝ) * Real.log (4 / 3 : ℝ) + tolerance) * singularNormalization N := by
  simpa only [show (1 : ℝ) / (3 / 4 : ℝ) = (4 / 3 : ℝ) by norm_num] using
    eventually_RealB_le_densityConstant_log_of_compact_retained_modes
      (densityConstant := (67619 / 10000 : ℝ)) (by norm_num)
      (b := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
      hkappa hbelow e h epsilon m hParameters hDensity hModes

end
end ImbalancedChen.P3BActualRetainedModeUpperTerminal

#print axioms ImbalancedChen.P3BSmoothOuterBudget.eventually_RealB_le_actual_smooth_budget_of_analytic_inputs
#print axioms ImbalancedChen.P3BSmoothOuterBudget.eventually_RealB_le_actual_smooth_budget_of_density_constant
#print axioms ImbalancedChen.P3BUpperWallTerminal.eventually_RealB_le_currentK_log_of_actual_smooth_upperWall_suppliers
#print axioms ImbalancedChen.P3BUpperWallTerminal.eventually_RealB_le_densityConstant_log_of_actual_smooth_upperWall_suppliers
#print axioms ImbalancedChen.P3BWallPaidTerminal.eventually_RealB_le_currentK_log_of_actual_smooth_logCube
#print axioms ImbalancedChen.P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_actual_smooth_logCube
#print axioms ImbalancedChen.P3BProjectedUpperTerminal.eventually_RealB_le_currentK_log_of_actual_projectedOrders
#print axioms ImbalancedChen.P3BProjectedUpperTerminal.eventually_RealB_le_densityConstant_log_of_actual_projectedOrders
#print axioms ImbalancedChen.P3BActualRetainedModeUpperTerminal.eventually_RealB_le_currentK_log_of_compact_retained_modes
#print axioms ImbalancedChen.P3BActualRetainedModeUpperTerminal.eventually_RealB_le_densityConstant_log_of_compact_retained_modes
#print axioms ImbalancedChen.P3BActualRetainedModeUpperTerminal.phaseI_threeQuarters_K0_actual_upper_instance
