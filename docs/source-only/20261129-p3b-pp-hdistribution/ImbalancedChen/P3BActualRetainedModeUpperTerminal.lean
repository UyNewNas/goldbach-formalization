import ImbalancedChen.P3BActualRetainedModeChartBudget
import ImbalancedChen.P3BProjectedUpperTerminal

/-! The fixed original compact policy reduces the physical upper bound
to its density and its retained signed Fourier modes. -/

namespace ImbalancedChen.P3BActualRetainedModeUpperTerminal

noncomputable section
open Filter Part3 Part3.ProperPowerChartSum P4B P4BOuterRampRoughness
open scoped Topology
open P3BActualAttachedCoarseCap P3BActualRetainedModeChartBudget P3BProjectedUpperTerminal
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion P3BActualSmoothCarrierWidening

/-- The enumeration cap contains every prime below the fixed rough cutoff. -/
def roughPrimeCap (N : ℕ) : ℕ := Nat.ceil ((N : ℝ)^thirdPrefixRho)

/- The original actual upper proof with its density constant explicit.
This parameter is the coefficient of the same physical density sum; it
is independent of any modulus-support cap. It permits the separately
authorized Phase I budget without asserting its density or signed-mode
inputs. All policies, widths, coefficients and quantifier order remain
those of the original consumer. -/
theorem eventually_RealB_le_densityConstant_log_of_compact_retained_modes
    {densityConstant : ℝ} (hDensityConstant : 0 < densityConstant)
    {b kappa : ℝ} (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hbelow : thirdPrefixRho < baseline b kappa)
    (e h epsilon : ℝ → ℝ) (m : ℝ → ℕ)
    (hParameters : ∀ delta : ℝ, 0 < delta →
      0 ≤ e delta ∧ e delta ≤ 1 / 384 ∧ 0 < epsilon delta ∧ epsilon delta ≤ e delta)
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let retain := fun P => actualExtendedThirdCompactUpperPolicy (e delta) (h delta) (m delta) P false
      physicalDensitySum (attachedUpperModuli 1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N)
        (attachedUpperCoefficient 1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N) ≤
          (densityConstant + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hModes : ∀ delta : ℝ, 0 < delta → ∀ omegaMax : ℝ, 0 < omegaMax →
      ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, Even N →
          let retain := fun P => actualExtendedThirdCompactUpperPolicy (e delta) (h delta) (m delta) P false
          let Q := activeModuli (e delta) (h delta) (epsilon delta) (m delta) N roughPrimeCap
          let rho := attachedUpperCoefficient 1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N
          ∀ j ∈ originalChartBank 2 (Real.exp omega * (N : ℝ)), ∀ order : Fin 2 → Fin 3,
            ∀ pair ∈ blockPairBank N order,
              (∃ t, blockPairWeight 2 b kappa omega N j order pair t ≠ 0) →
              ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
              ‖finiteProductSignedError (widenedCarrier omega N) Q N (fun q => (rho q : ℂ))
                (modeBlockMass 2 N j order pair xi)‖ ≤ D * (N : ℝ) / Real.log (N : ℝ)^17) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤ (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N := by
  let retain (delta : ℝ) (P : ℕ) := actualExtendedThirdCompactUpperPolicy (e delta) (h delta) (m delta) P false
  have hEpsilon (delta : ℝ) (hdelta : 0 < delta) :
      0 < epsilon delta ∧ epsilon delta ≤ 1 ∧ (epsilon delta)^2 ≤ thirdPrefixRho := by
    obtain ⟨_, he, hEps, hEpsLe⟩ := hParameters delta hdelta
    have hOne : epsilon delta ≤ 1 := by linarith only [he, hEpsLe]
    have hSquare : (epsilon delta)^2 ≤ epsilon delta := by
      nlinarith only [mul_nonneg hEps.le (sub_nonneg.mpr hOne)]
    exact ⟨hEps, hOne, hSquare.trans (by unfold thirdPrefixRho; linarith only [he, hEpsLe])⟩
  have hCap (delta : ℝ) (_ : 0 < delta) : ∀ᶠ N : ℕ in atTop, Even N →
      (N : ℝ) ^ (1 * thirdPrefixRho) ≤ (roughPrimeCap N : ℝ) := by
    exact Eventually.of_forall fun N _ => by
      simpa only [roughPrimeCap, one_mul] using Nat.le_ceil ((N : ℝ)^thirdPrefixRho)
  refine eventually_RealB_le_densityConstant_log_of_actual_projectedOrders (densityConstant := densityConstant) hDensityConstant
    (nu := 1) (r := thirdPrefixRho) (K := 1) (theta := thirdPrefixTheta)
    hb hb1 hkappa (by norm_num) (by norm_num [thirdPrefixRho]) (by norm_num [thirdPrefixRho])
    (by simpa only [one_mul] using hbelow) (by norm_num)
    (by norm_num [thirdPrefixTheta]) (by norm_num [thirdPrefixTheta]) epsilon retain (fun _ => roughPrimeCap)
    hEpsilon hCap hDensity ?_ ?_
  · intro delta hdelta
    obtain ⟨he₀, he, _, hEpsLe⟩ := hParameters delta hdelta
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    intro _ q _ hq
    simpa only [one_mul] using attachedUpperCoefficient_nonzero_le_coarse_cap
      roughPrimeCap hN he₀ he hEpsLe hq
  · intro delta hdelta omegaMax hOmegaMax
    have hBaseline : 0 < baseline b kappa := (by norm_num [thirdPrefixRho] : 0 < thirdPrefixRho).trans hbelow
    let a := baseline b kappa / 2
    have ha : 0 < a := half_pos hBaseline
    obtain ⟨omega, hOmega, hSmall, D, hD, hLow⟩ := hModes delta hdelta (min omegaMax (a / 2))
      (lt_min hOmegaMax (half_pos ha))
    have hOmegaGap : 2 * omega ≤ baseline b kappa - a := by
      have h := hSmall.trans (min_le_right omegaMax (a / 2))
      dsimp only [a] at h ⊢
      linarith only [h]
    obtain ⟨he₀, he, _, hEpsLe⟩ := hParameters delta hdelta
    exact ⟨omega, hOmega, hSmall.trans (min_le_left _ _),
      eventually_projectedOrder_signedError_of_actual_retained_modes 2 (m delta)
        hb ha hOmega hOmegaGap he₀ he hEpsLe roughPrimeCap hD hLow⟩

/-- Original frozen-currentK statement, preserved as an instance of
the same density-constant proof. -/
theorem eventually_RealB_le_currentK_log_of_compact_retained_modes
    {b kappa : ℝ} (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hbelow : thirdPrefixRho < baseline b kappa)
    (e h epsilon : ℝ → ℝ) (m : ℝ → ℕ)
    (hParameters : ∀ delta : ℝ, 0 < delta →
      0 ≤ e delta ∧ e delta ≤ 1 / 384 ∧ 0 < epsilon delta ∧ epsilon delta ≤ e delta)
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      let retain := fun P => actualExtendedThirdCompactUpperPolicy (e delta) (h delta) (m delta) P false
      physicalDensitySum (attachedUpperModuli 1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N)
        (attachedUpperCoefficient 1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N) ≤
          (currentK + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hModes : ∀ delta : ℝ, 0 < delta → ∀ omegaMax : ℝ, 0 < omegaMax →
      ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, Even N →
          let retain := fun P => actualExtendedThirdCompactUpperPolicy (e delta) (h delta) (m delta) P false
          let Q := activeModuli (e delta) (h delta) (epsilon delta) (m delta) N roughPrimeCap
          let rho := attachedUpperCoefficient 1 thirdPrefixRho (epsilon delta) retain roughPrimeCap N
          ∀ j ∈ originalChartBank 2 (Real.exp omega * (N : ℝ)), ∀ order : Fin 2 → Fin 3,
            ∀ pair ∈ blockPairBank N order,
              (∃ t, blockPairWeight 2 b kappa omega N j order pair t ≠ 0) →
              ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
              ‖finiteProductSignedError (widenedCarrier omega N) Q N (fun q => (rho q : ℂ))
                (modeBlockMass 2 N j order pair xi)‖ ≤ D * (N : ℝ) / Real.log (N : ℝ)^17) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤ (currentK * Real.log (1 / b) + tolerance) * singularNormalization N := by
  exact eventually_RealB_le_densityConstant_log_of_compact_retained_modes (densityConstant := currentK)
    (by norm_num [currentK]) hb hb1 hkappa hbelow e h epsilon m hParameters hDensity hModes

end
end ImbalancedChen.P3BActualRetainedModeUpperTerminal

#print axioms ImbalancedChen.P3BActualRetainedModeUpperTerminal.eventually_RealB_le_densityConstant_log_of_compact_retained_modes
