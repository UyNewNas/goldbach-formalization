import ImbalancedChen.P4ACompactCoefficientSupportExponent
import ImbalancedChen.P5U7OriginalArithmeticMeanUpper
import ImbalancedChen.P5zUpsilon7OriginalSlot
import ImbalancedChen.P5zUpsilon8OriginalSlot
import ImbalancedChen.P5zUpsilon9OriginalSlot

/-! The three original positive costs use the same compact upper physical
coefficient. The actual support and canonical cap are proved here. The
remaining estimates are its density at the first-stage K0 and the signed
errors of the original labels. -/

namespace ImbalancedChen.P5OriginalCoefficientArithmetic

noncomputable section

open Filter
open P5U7OriginalPhysicalPP (weight3 weight4)
open P5U8SharpKSource (physicalWeight)

theorem eventually_S1_U789_le_of_compact_upper {e h epsilon : ℝ} {m : ℕ}
    (he : e ≤ 1 / 384) (hprecision : 0 < epsilon) (hreserve : epsilon ≤ 2 * e) :
    let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
    let Q := attachedUpperModuli 1 thirdPrefixRho epsilon policy id
    let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon policy id
    (∀ᶠ N : ℕ in atTop, Even N → physicalDensitySum (Q N) (rho N) ≤
      K0 * (singularSeries N / Real.log (N : ℝ))) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      |Part3.primeProductSignedError 3 N N (Q N) (rho N) (weight3 N) +
        Part3.primeProductSignedError 4 N N (Q N) (rho N) (weight4 N)| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ 3) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      |Part3.primeProductSignedError 3 N N (Q N) (rho N) (physicalWeight N)| ≤
        C * (N : ℝ) / Real.log (N : ℝ) ^ 3) →
    (∀ j : Fin 3, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      |Part3.primeProductSignedError 3 N N (Q N) (rho N) (p5z_u9_orderedPhysicalWeight j N)| ≤
        C * (N : ℝ) / Real.log (N : ℝ) ^ 3) →
    ∀ delta : ℝ, 0 < delta → ∀ᶠ N : ℕ in atTop, Even N →
      currentChenUpsilon7 N ≤ (savedU7 + delta) * singularNormalization N ∧
      currentChenUpsilon8 N ≤ (savedU8 + delta) * singularNormalization N ∧
      currentChenUpsilon9 N ≤ (savedU9 + delta) * singularNormalization N := by
  dsimp only
  intro hdensity hPP7 hPP8 hPP9
  have hk : 0 < K0 := by norm_num [K0]
  have hpSmall : epsilon < 1 / 8 := by linarith only [he, hreserve]
  have hpR : epsilon ^ 2 ≤ thirdPrefixRho := by
    have hle : epsilon ≤ 1 / 192 := by linarith only [he, hreserve]
    apply (pow_le_pow_left₀ hprecision.le hle 2).trans
    norm_num [thirdPrefixRho]
  have hR1 : (1 : ℝ) * thirdPrefixRho < 1 := by norm_num [thirdPrefixRho]
  have hTheta : 0 ≤ thirdPrefixTheta := by norm_num [thirdPrefixTheta]
  let L : ℕ → Prop := fun _ => True
  let policy := fun N => actualExtendedThirdCompactUpperPolicy e h m N false
  let Q := attachedUpperModuli 1 thirdPrefixRho epsilon policy id
  let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon policy id
  have hL : ∀ᶠ N : ℕ in atTop, Even N → L N :=
    Filter.Eventually.of_forall (fun _ _ => trivial)
  have hcap : ∀ᶠ N : ℕ in atTop, Even N → L N →
      (N : ℝ) ^ ((1 : ℝ) * thirdPrefixRho) ≤ (id N : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    intro _ _
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    simpa only [id_eq, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hNr hR1.le
  have hscope : ∀ᶠ N : ℕ in atTop, Even N → L N → ∀ q : ℕ,
      q ∈ Q N → rho N q ≠ 0 → (q : ℝ) ≤ (N : ℝ) ^ thirdPrefixTheta := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    intro _ _ q _ hq
    exact (P4ACompactCoefficientSupportExponent.attachedUpperCoefficient_ne_zero_lt_theta
      e h epsilon m N id hN he hreserve hq).le
  have hd : ∀ᶠ N : ℕ in atTop, Even N → L N →
      physicalDensitySum (Q N) (rho N) ≤ K0 * (singularSeries N / Real.log (N : ℝ)) :=
    hdensity.mono (fun _ hN hEven _ => hN hEven)
  obtain ⟨C₇, hC₇, hp₇⟩ := hPP7
  obtain ⟨C₈, hC₈, hp₈⟩ := hPP8
  have hJ7 : 0 ≤ p5U7OriginalOmegaIntegral 1 :=
    (show 0 ≤ lowerU7AtK0 / K0 by norm_num [lowerU7AtK0, K0]).trans
      P5OriginalU7IntegralCertificate.original_integral_endpoints.2
  have h7 := p5z_eventually_u7_le_kJ_of_fixed_actual_rho (p5U7OriginalOmegaIntegral 1)
    K0 1 thirdPrefixRho epsilon thirdPrefixTheta hJ7 hk.le (by norm_num) hprecision hpSmall
    hpR hR1 hTheta policy id L
    (fun eta heta => (p5U7Original_eventually_arithmetic_mass_le_integral eta heta).mono
      (fun _ hN _ => hN)) hL hcap hscope hd
    ⟨C₇, hC₇, hp₇.mono (fun _ hN hEven _ => hN hEven)⟩
  have h8 := p5z_eventually_u8_le_kJ_of_fixed_actual_rho K0 1 thirdPrefixRho epsilon
    thirdPrefixTheta hk.le (by norm_num) hprecision hpSmall hpR hR1 hTheta
    policy id L hL hcap hscope hd
    ⟨C₈, hC₈, hp₈.mono (fun _ hN hEven _ => hN hEven)⟩
  have h9 := p5z_eventually_u9_le_kJ_of_fixed_actual_rho K0 1 thirdPrefixRho epsilon
    thirdPrefixTheta hk.le (by norm_num) hprecision hpSmall hpR hR1 hTheta
    policy id L hL hcap hscope hd
    (fun j => by
      obtain ⟨C, hC, hN⟩ := hPP9 j
      exact ⟨C, hC, hN.mono (fun _ hp hEven _ => hp hEven)⟩)
  have hc7 : K0 * p5U7OriginalOmegaIntegral 1 ≤ savedU7 := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp P5OriginalU7IntegralCertificate.original_integral_endpoints.1
  have hc8 : K0 * currentChenUpsilon8HarmonicIntegral ≤ savedU8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp P5OriginalU8IntegralCertificate.original_integral_endpoints.1
  have hc9 : K0 * currentChenUpsilon9HarmonicIntegral ≤ savedU9 := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp P5OriginalU9IntegralCertificate.original_integral_endpoints.1
  intro delta hdelta
  filter_upwards [h7 delta hdelta, h8 delta hdelta, h9 delta hdelta, eventually_singularNormalization_pos]
    with N h7N h8N h9N hH
  intro hEven
  refine ⟨(h7N hEven).trans ?_, (h8N hEven).trans ?_, (h9N hEven).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hc7]) hH.le
  · exact mul_le_mul_of_nonneg_right (by linarith only [hc8]) hH.le
  · exact mul_le_mul_of_nonneg_right (by linarith only [hc9]) hH.le

end

end ImbalancedChen.P5OriginalCoefficientArithmetic
