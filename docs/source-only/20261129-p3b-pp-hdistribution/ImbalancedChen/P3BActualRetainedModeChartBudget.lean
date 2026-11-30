import ImbalancedChen.P3BActualAttachedCoarseCap
import ImbalancedChen.P3BActualFourierLowModeReduction

/-! Retained modes on the original compact policy supply the projected
chart-order bound used in the terminal physical upper estimate. -/

namespace ImbalancedChen.P3BActualRetainedModeChartBudget

noncomputable section
open Classical Filter Finset Part3 Part3.ProperPowerChartSum
open scoped Topology
open P5Z.HBRightClosedDyadicRoles
open P3BActualAttachedCoarseCap P3BActualFourierLowModeReduction
open P3BActualSmoothBlockOrders P3BActualSmoothChartPartition P3BActualSmoothFourierInsertion
open P3BActualSmoothProjectedCharts P3BActualSmoothReciprocalLogJets P3BActualSmoothCarrierWidening

private theorem blockPairMass_eq_zero_of_unoccupied
    (K : ℕ) (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block)
    (hEmpty : ¬ ∃ t, blockPairWeight K b kappa width N j order pair t ≠ 0) :
    blockPairMass K b kappa width N j order pair = 0 := by
  have hWeight (t : Fin 2 → Fin (N + 1)) : blockPairWeight K b kappa width N j order pair t = 0 :=
    not_ne_iff.mp (fun ht => hEmpty ⟨t, ht⟩)
  funext m
  unfold blockPairMass finiteProductMass
  simp only [Pi.zero_apply, hWeight, ite_self, sum_const_zero]

theorem eventually_projectedOrder_signedError_of_actual_retained_modes
    (K m : ℕ) {b kappa width a e h epsilon : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    (he₀ : 0 ≤ e) (he : e ≤ 1 / 384) (hepsilon : epsilon ≤ e) (cap : ℕ → ℕ)
    {D : ℝ} (hD : 0 ≤ D)
    (hModes : ∀ᶠ N : ℕ in atTop, Even N →
      let retain := fun P => actualExtendedThirdCompactUpperPolicy e h m P false
      let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
      let Q := activeModuli e h epsilon m N cap
      ∀ j ∈ originalChartBank 2 (Real.exp width * (N : ℝ)), ∀ order : Fin 2 → Fin 3,
        ∀ pair ∈ blockPairBank N order,
          (∃ t, blockPairWeight K b kappa width N j order pair t ≠ 0) →
          ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N (fun q => (rho q : ℂ))
            (modeBlockMass K N j order pair xi)‖ ≤ D * (N : ℝ) / Real.log (N : ℝ)^17) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let retain := fun P => actualExtendedThirdCompactUpperPolicy e h m P false
      let Q := attachedUpperModuli 1 thirdPrefixRho epsilon retain cap N
      let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
      ∀ j ∈ originalChartBank 2 (Real.exp width * (N : ℝ)), ∀ order : Fin 2 → Fin 3,
        ‖finiteProductSignedError (physicalCarrier width N) Q N (fun q => (rho q : ℂ))
            (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ)^j i)
              (projectedChartWeight K b kappa width N j) order)‖ ≤
          C * (N : ℝ) / Real.log (N : ℝ)^5 := by
  obtain ⟨E, hE, hFromModes⟩ := eventually_signedBlock_of_retained_modes K b kappa width hwidth
    (θ := thirdPrefixTheta) (by norm_num [thirdPrefixTheta]) (by norm_num [thirdPrefixTheta]) hD
  refine ⟨(1 / Real.log 2 + 2)^12 * E, by positivity, ?_⟩
  filter_upwards [hFromModes, hModes, eventually_active_chart_logScale_ge_two hb ha hwidth hgap,
    eventually_one_le_nat_log, eventually_ge_atTop (2 : ℕ)]
    with N hFromModesN hModesN hPlateau hlog hN
  intro hEven
  dsimp only
  intro j hj order
  apply projectedChartSignedError_le_logFifth_of_blocks K b kappa width N j order _ _ _ hE hlog
  intro pair hPair
  by_cases hOcc : ∃ t, blockPairWeight K b kappa width N j order pair t ≠ 0
  · rw [finiteProductSignedError_eq_activeModuli e h epsilon m N N cap]
    obtain ⟨t, ht⟩ := hOcc
    have hChart : chartWeight b kappa width N j t ≠ 0 := by
      intro hz
      apply ht
      simp only [blockPairWeight, hz, Complex.ofReal_zero, zero_mul]
    have hQ : activeModuli e h epsilon m N cap ⊆ Ioc 0 (Nat.floor ((N : ℝ)^thirdPrefixTheta)) := by
      intro q hq
      obtain ⟨hqpos, _, _, _, hqCap⟩ := activeModuli_geometry e h epsilon m N cap hN he₀ he hepsilon hq
      exact mem_Ioc.mpr ⟨hqpos, Nat.le_floor hqCap⟩
    exact hFromModesN j (hPlateau j t hChart).2 order pair _ _ hQ
      (fun q hq => (activeModuli_geometry e h epsilon m N cap hN he₀ he hepsilon hq).2.2.2.1)
      (hModesN hEven j hj order pair hPair ⟨t, ht⟩)
  · rw [blockPairMass_eq_zero_of_unoccupied K b kappa width N j order pair hOcc]
    simp only [finiteProductSignedError, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, norm_zero]
    positivity

end
end ImbalancedChen.P3BActualRetainedModeChartBudget
