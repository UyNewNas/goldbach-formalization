import ImbalancedChen.P3BActualFourierEnvelopeAsymptotic
import ImbalancedChen.P3BActualSmoothCarrierWidening

/-! The original weighted block estimate reduces to the retained separated
Fourier modes. The remaining signed estimate uses the same moduli and mean. -/

namespace ImbalancedChen.P3BActualFourierLowModeReduction

noncomputable section
open Filter Finset Part3
open scoped Topology
open P5Z.HBRightClosedDyadicRoles
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion
open P3BActualFourierEnvelopeAsymptotic P3BActualSmoothCarrierWidening

/-- A uniform signed low-mode estimate on the enlarged complete-product
carrier pays each original occupied block at the required logarithmic order. -/
theorem eventually_signedBlock_of_retained_modes
    (K : ℕ) (b kappa width : ℝ) (hwidth : 0 < width)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) {D : ℝ} (hD : 0 ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (j : Fin 2 → ℕ), (∀ i, 2 ≤ Real.log ((2 : ℝ)^j i)) →
      ∀ (order : Fin 2 → Fin 3) (pair : List Block × List Block)
        (Q : Finset ℕ) (rho : ℕ → ℂ),
        Q ⊆ Ioc 0 (Nat.floor ((N : ℝ)^θ)) → (∀ q ∈ Q, ‖rho q‖ ≤ 1) →
        (∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
          ‖finiteProductSignedError (widenedCarrier width N) Q N rho
            (modeBlockMass K N j order pair xi)‖ ≤ D * (N : ℝ) / Real.log (N : ℝ)^17) →
        ‖finiteProductSignedError (physicalCarrier width N) Q N rho
          (blockPairMass K b kappa width N j order pair)‖ ≤ E * (N : ℝ) / Real.log (N : ℝ)^17 := by
  let c := 4096 * Real.exp width
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc1 : 1 ≤ c := by
    have he := Real.one_le_exp_iff.mpr hwidth.le
    dsimp only [c]
    linarith
  obtain ⟨M, hM, hBudget⟩ := eventually_signedModeError_le_linear_log_power
    (C := c + 1) (by positivity) hθ hθ1
  obtain ⟨C₁, C₂, hC₁, hC₂, hFourier⟩ :=
    exists_signedBlock_fourier_truncation_bound 162 K b kappa width hwidth
  refine ⟨C₁ * D + C₂ * M, by positivity, ?_⟩
  filter_upwards [hBudget, eventually_ge_atTop (2 : ℕ)] with N hAtN hN
  intro j hj order pair Q rho hQ hRho hLow
  let Y := Nat.ceil (c * (N : ℝ))
  let H := 1 + Real.log (N : ℝ)
  let V := Real.log (N : ℝ)
  have hVp : 0 < V := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hH : 1 ≤ H := le_add_of_nonneg_right hVp.le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hY : N ≤ Y := by
    have hprod : (N : ℝ) ≤ c * (N : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hc1
    exact_mod_cast hprod.trans (Nat.le_ceil (c * (N : ℝ)))
  have hYCap : (Y : ℝ) ≤ (c + 1) * (N : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hc.le (Nat.cast_nonneg N))
    change (Y : ℝ) < c * (N : ℝ) + 1 at hceil
    linarith
  have hB : widenedCarrier width N ⊆ Icc 1 Y := by
    have hYEq : 4096 * (Real.exp width * (N : ℝ)) = c * (N : ℝ) := by
      dsimp only [c]
      rw [mul_assoc]
    simp only [widenedCarrier, hYEq, Y]
    exact Subset.rfl
  have hAll (xi : EuclideanSpace ℝ (Fin 2)) :
      ‖finiteProductSignedError (widenedCarrier width N) Q N rho
        (modeBlockMass K N j order pair xi)‖ ≤ M * (N : ℝ) * H^145 :=
    hAtN K Y j order pair _ Q rho xi hY hYCap hB hQ hRho
  have hHV : V ≤ H := by dsimp only [H, V]; linarith
  have hPow : V^17 ≤ H^17 := pow_le_pow_left₀ hVp.le hHV 17
  have hDiv : (N : ℝ) / H^17 ≤ (N : ℝ) / V^17 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hVp _) hPow
  rw [blockPairSignedError_eq_widened K b kappa width N hN hwidth j order pair Q rho]
  calc
    _ ≤ C₁ * (D * (N : ℝ) / V^17) + (C₂ / H^162) * (M * (N : ℝ) * H^145) :=
      hFourier N hN j hj order pair _ Q rho H _ _ hH (by positivity) (by positivity) hLow hAll
    _ = C₁ * (D * (N : ℝ) / V^17) + C₂ * M * ((N : ℝ) / H^17) := by
      have hPowSplit : H^162 = H^17 * H^145 := by rw [← pow_add]
      have hHp : 0 < H := zero_lt_one.trans_le hH
      rw [hPowSplit]
      field_simp <;> ring
    _ ≤ C₁ * (D * (N : ℝ) / V^17) + C₂ * M * ((N : ℝ) / V^17) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hDiv (mul_nonneg hC₂ hM.le)) _
    _ = _ := by ring

end
end ImbalancedChen.P3BActualFourierLowModeReduction
