import ImbalancedChen.P3BActualFourierLowModeReduction

/-! The retained-mode estimate gives the projected order bound for any
one-bounded modulus coefficient with sublinear support. -/

namespace ImbalancedChen.P3BRetainedModeProjection

noncomputable section
open Classical Filter Finset Part3 Part3.ProperPowerChartSum
open scoped Topology
open P5Z.HBRightClosedDyadicRoles
open P3BActualFourierLowModeReduction P3BActualSmoothBlockOrders P3BActualSmoothChartPartition
open P3BActualSmoothFourierInsertion P3BActualSmoothProjectedCharts P3BActualSmoothReciprocalLogJets
open P3BActualSmoothCarrierWidening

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

theorem eventually_projectedOrder_signedError_of_retained_modes
    (K : ℕ) {b kappa width a θ : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) (Q : ℕ → Finset ℕ) (rho : ℕ → ℕ → ℂ)
    (hQ : ∀ᶠ N : ℕ in atTop, Even N →
      Q N ⊆ Ioc 0 (Nat.floor ((N : ℝ)^θ)) ∧ ∀ q ∈ Q N, ‖rho N q‖ ≤ 1)
    {D : ℝ} (hD : 0 ≤ D)
    (hModes : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ j ∈ originalChartBank 2 (Real.exp width * (N : ℝ)), ∀ order : Fin 2 → Fin 3,
        ∀ pair ∈ blockPairBank N order,
          (∃ t, blockPairWeight K b kappa width N j order pair t ≠ 0) →
          ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) (Q N) N (rho N)
            (modeBlockMass K N j order pair xi)‖ ≤ D * (N : ℝ) / Real.log (N : ℝ)^17) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ j ∈ originalChartBank 2 (Real.exp width * (N : ℝ)), ∀ order : Fin 2 → Fin 3,
        ‖finiteProductSignedError (physicalCarrier width N) (Q N) N (rho N)
            (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ)^j i)
              (projectedChartWeight K b kappa width N j) order)‖ ≤
          C * (N : ℝ) / Real.log (N : ℝ)^5 := by
  obtain ⟨E, hE, hFromModes⟩ := eventually_signedBlock_of_retained_modes K b kappa width hwidth hθ hθ1 hD
  refine ⟨(1 / Real.log 2 + 2)^12 * E, by positivity, ?_⟩
  filter_upwards [hFromModes, hQ, hModes,
    eventually_active_chart_logScale_ge_two hb ha hwidth hgap, eventually_one_le_nat_log]
    with N hFromModesN hQN hModesN hPlateau hlog
  intro hEven j hj order
  apply projectedChartSignedError_le_logFifth_of_blocks K b kappa width N j order _ _ _ hE hlog
  intro pair hPair
  by_cases hOcc : ∃ t, blockPairWeight K b kappa width N j order pair t ≠ 0
  · obtain ⟨t, ht⟩ := hOcc
    have hChart : chartWeight b kappa width N j t ≠ 0 := by
      intro hz
      apply ht
      simp only [blockPairWeight, hz, Complex.ofReal_zero, zero_mul]
    exact hFromModesN j (hPlateau j t hChart).2 order pair _ _ (hQN hEven).1 (hQN hEven).2
      (hModesN hEven j hj order pair hPair ⟨t, ht⟩)
  · rw [blockPairMass_eq_zero_of_unoccupied K b kappa width N j order pair hOcc]
    simp only [finiteProductSignedError, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, norm_zero]
    positivity

theorem finiteProductSignedError_eq_of_filter_zero_moduli (B Q : Finset ℕ)
    (N : ℕ) (rho c : ℕ → ℂ) :
    finiteProductSignedError B Q N rho c =
      finiteProductSignedError B (Q.filter (fun q => rho q ≠ 0)) N rho c := by
  unfold finiteProductSignedError
  symm
  apply sum_subset (filter_subset _ _)
  intro q hq hNot
  have hzero : rho q = 0 := not_ne_iff.mp (fun h => hNot (mem_filter.mpr ⟨hq, h⟩))
  rw [hzero, zero_mul]

end
end ImbalancedChen.P3BRetainedModeProjection
