import ImbalancedChen.P3BRetainedModeProjection
import ImbalancedChen.P3BProjectedUpperTerminal

/-! The retained-mode upper reduction for an actual attached policy.
The chosen policy and cap are shared by density and signed distribution. -/

namespace ImbalancedChen.P3BRetainedModeUpperTerminal

noncomputable section
open Classical Filter Finset Part3 Part3.ProperPowerChartSum P4B P4BOuterRampRoughness
open scoped Topology
open P3BActualSmoothBlockOrders P3BActualSmoothFourierInsertion P3BActualSmoothCarrierWidening
open P3BRetainedModeProjection P3BProjectedUpperTerminal

theorem eventually_RealB_le_currentK_log_of_attached_retained_modes
    {b kappa nu r K theta : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (hkappa : 0 < kappa)
    (hnu : 0 < nu) (hr : 0 < r) (hsieve : nu * r < 1) (hbelow : nu * r < baseline b kappa)
    (hK : 0 < K) (hTheta : 0 ≤ theta) (hTheta1 : theta < 1)
    (epsilon : ℝ → ℝ) (retain : ℝ → ℕ → List ℕ → Bool) (cap : ℝ → ℕ → ℕ)
    (hepsilon : ∀ delta : ℝ, 0 < delta →
      0 < epsilon delta ∧ epsilon delta ≤ 1 ∧ (epsilon delta)^2 ≤ r)
    (hcap : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      (N : ℝ)^(nu * r) ≤ (cap delta N : ℝ))
    (hDensity : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      physicalDensitySum (attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N)
        (attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N) ≤
          (currentK + delta) * (singularSeries N / Real.log (N : ℝ)))
    (hActive : ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      ∀ q ∈ attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N,
        attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N q ≠ 0 →
          (q : ℝ) ≤ K * (N : ℝ)^theta)
    (hModes : ∀ delta : ℝ, 0 < delta → ∀ omegaMax : ℝ, 0 < omegaMax →
      ∃ omega : ℝ, 0 < omega ∧ omega ≤ omegaMax ∧
        ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, Even N →
          let Q := attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N
          let rho := attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N
          ∀ j ∈ originalChartBank 2 (Real.exp omega * (N : ℝ)), ∀ order : Fin 2 → Fin 3,
            ∀ pair ∈ blockPairBank N order,
              (∃ t, blockPairWeight 2 b kappa omega N j order pair t ≠ 0) →
              ∀ xi : EuclideanSpace ℝ (Fin 2), ‖xi‖ ≤ 1 + Real.log (N : ℝ) →
              ‖finiteProductSignedError (widenedCarrier omega N) Q N (fun q => (rho q : ℂ))
                (modeBlockMass 2 N j order pair xi)‖ ≤ D * (N : ℝ) / Real.log (N : ℝ)^17) :
    ∀ tolerance : ℝ, 0 < tolerance → ∀ᶠ N : ℕ in atTop, Even N →
      (RealB b N : ℝ) ≤ (currentK * Real.log (1 / b) + tolerance) * singularNormalization N := by
  refine eventually_RealB_le_currentK_log_of_actual_projectedOrders hb hb1 hkappa hnu hr hsieve hbelow
    hK hTheta hTheta1 epsilon retain cap hepsilon hcap hDensity hActive ?_
  intro delta hdelta omegaMax hOmegaMax
  let a := baseline b kappa / 2
  have ha : 0 < a := half_pos ((mul_pos hnu hr).trans hbelow)
  obtain ⟨omega, hOmega, hSmall, D, hD, hLow⟩ := hModes delta hdelta (min omegaMax (a / 2))
    (lt_min hOmegaMax (half_pos ha))
  have hOmegaGap : 2 * omega ≤ baseline b kappa - a := by
    have h := hSmall.trans (min_le_right omegaMax (a / 2))
    dsimp only [a] at h ⊢
    linarith only [h]
  let Q₀ (N : ℕ) := attachedUpperModuli nu r (epsilon delta) (retain delta) (cap delta) N
  let rho₀ (N q : ℕ) := attachedUpperCoefficient nu r (epsilon delta) (retain delta) (cap delta) N q
  let rho (N q : ℕ) : ℂ := (rho₀ N q : ℂ)
  let Q (N : ℕ) := (Q₀ N).filter (fun q => rho N q ≠ 0)
  let θ := (theta + 1) / 2
  have hθ : 0 ≤ θ := by dsimp only [θ]; linarith only [hTheta]
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith only [hTheta1]
  have hGap : theta < θ := by dsimp only [θ]; linarith only [hTheta1]
  have hQ : ∀ᶠ N : ℕ in atTop, Even N →
      Q N ⊆ Ioc 0 (Nat.floor ((N : ℝ)^θ)) ∧ ∀ q ∈ Q N, ‖rho N q‖ ≤ 1 := by
    filter_upwards [hActive delta hdelta, eventually_const_mul_rpow_le_rpow K hGap] with N hActiveN hPower
    intro hEven
    constructor
    · intro q hq
      have hd : q ∈ Q₀ N ∧ rho N q ≠ 0 := mem_filter.mp hq
      have hsq : Squarefree q := actualSmallRoughModuli_squarefree _ _ _ _ _ hd.1
      have hnz : rho₀ N q ≠ 0 := fun hz => hd.2 (by simp only [rho, hz, Complex.ofReal_zero])
      have hSmall := (hActiveN hEven q hd.1 hnz).trans hPower
      exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, Nat.le_floor hSmall⟩
    · intro q _
      change ‖(rho₀ N q : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact actualSmallRoughRho_abs_le_one _ _ _ _ _ _ _
  obtain ⟨C, hC, hOrders⟩ := eventually_projectedOrder_signedError_of_retained_modes 2
    hb ha hOmega hOmegaGap hθ hθ1 Q rho hQ hD (by
      filter_upwards [hLow] with N hLowN
      intro hEven j hj order pair hPair hOcc xi hXi
      rw [← finiteProductSignedError_eq_of_filter_zero_moduli _ (Q₀ N) N (rho N)]
      exact hLowN hEven j hj order pair hPair hOcc xi hXi)
  refine ⟨omega, hOmega, hSmall.trans (min_le_left _ _), C, hC, ?_⟩
  filter_upwards [hOrders] with N hOrdersN
  intro hEven
  dsimp only
  intro j hj order
  rw [finiteProductSignedError_eq_of_filter_zero_moduli _ (Q₀ N) N (rho N)]
  exact hOrdersN hEven j hj order

end
end ImbalancedChen.P3BRetainedModeUpperTerminal
