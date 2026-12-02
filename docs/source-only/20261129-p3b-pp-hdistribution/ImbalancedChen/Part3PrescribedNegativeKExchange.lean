import ImbalancedChen.Part3PrescribedTensorOrbitExchange
import ImbalancedChen.Part3ComplexOrderKPositiveFloor

/-! Absolute exchange in the literal original negative K-transform,
using the common positive floor for the original orbit atoms. -/
noncomputable section

namespace ImbalancedChen.Part3.ActualOppositeBruhatCoordinates20261112
open Set MeasureTheory
abbrev posMeasure : Measure ℝ := volume.restrict (Ioi 0)
end ImbalancedChen.Part3.ActualOppositeBruhatCoordinates20261112

namespace ImbalancedChen.Part3.ActualOppositeBesselTransform20261112
open Set MeasureTheory
open ActualOppositeBruhatCoordinates20261112 ComplexOrderKBridgeSourceOnly

def kTransform (ν : ℂ) (Φ : ℝ → ℂ) : ℂ :=
  ∫ q,complexOrderK (2*ν) q*Φ q/(q : ℂ) ∂posMeasure
end ImbalancedChen.Part3.ActualOppositeBesselTransform20261112

namespace ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112
open Set Filter MeasureTheory Complex
open scoped BigOperators
open PrescribedLogTensorWindows20261112 PrescribedLogTensorCoefficients20261112
open PrescribedLogTensorExpansion20261112 PrescribedTensorOrbitExchange20261112
open ActualOppositeBesselTransform20261112 ActualOppositeBruhatCoordinates20261112
open ActualMarkedBruhatTest20261112 CompactCuspGeometricFubini20261025a
open ComplexOrderKBridgeSourceOnly
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (e spectralTest)

def transformKernel (ν : ℂ) (q : Modes) (t : ℝ) : ℂ :=
  complexOrderK (2*ν) t*orbit q t/(t:ℂ)

private theorem orbit_measurable (q : Modes) : Measurable (orbit q) := by
  let ψ := pattern q.1.1 q.2.1
  let φ := rightPattern q.1.2 q.2.2
  have hψ : Measurable ψ := (pattern_test q.1.1 q.2.1).1.measurable
  have hφ : Measurable φ := (right_test q.1.2 q.2.2).1.measurable
  let F := fun p : (ℝ × ℝ) × ℝ =>
    orbitTestKernel (-1) ψ φ ((p.1.1/(4*Real.pi))^2) p.1.2 p.2
  have hF : Measurable F := by
    unfold F orbitTestKernel radialWeight e
    fun_prop
  have h1 := hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have h2 := h1.integral_prod_right' (ν := (volume : Measure ℝ))
  have h0 : Measurable (fun t : ℝ => ((4*Real.pi/t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.div measurable_id)
  exact h0.mul (continuous_star.measurable.comp h2.measurable)

private theorem transformKernel_measurable (ν : ℂ) (q : Modes) :
    Measurable (transformKernel ν q) :=
  ((k_measurable (2*ν)).mul (orbit_measurable q)).div Complex.continuous_ofReal.measurable

theorem transform_mass (ell : D4 → ℤ) {Y : ℝ} (hY : 0<Y) (ν : ℂ) :
    (∀ q,Integrable (fun t => c ell Y q*transformKernel ν q t) posMeasure) ∧
      Summable (fun q : Modes => ∫ t,‖c ell Y q*transformKernel ν q t‖ ∂posMeasure) := by
  let δ := qFloor Y
  let K := Real.exp (2 * (|(2*ν).re|+1)^2 / (δ/2))
  let C := orbitBound Y*K/δ
  let E := fun t : ℝ => Real.exp (-t/2)
  have hδ : 0 < δ := qFloor_pos hY
  have hC : 0 ≤ C := by dsimp [C, orbitBound]; positivity
  have IE : Integrable E posMeasure := by
    have H := integrableOn_exp_mul_Ioi (a := -(1/2)) (by norm_num) (0:ℝ)
    change IntegrableOn E (Ioi (0:ℝ))
    apply H.congr
    filter_upwards with t
    dsimp [E]; congr 1; ring
  have dom (q : Modes) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      ‖c ell Y q*transformKernel ν q t‖ ≤ (‖c ell Y q‖*C)*E t := by
    have ht0 : 0<t := ht
    rw [show c ell Y q*transformKernel ν q t =
      (c ell Y q*orbit q t)*complexOrderK (2*ν) t/(t:ℂ) by unfold transformKernel; ring]
    by_cases hz : t < δ
    · rw [orbit_zero ell hY ht0 hz, zero_mul, zero_div, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) hC) (Real.exp_pos _).le
    · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_eq_mul_inv]
      calc
        _ ≤ (‖c ell Y q‖*orbitBound Y)*(K*E t)*δ⁻¹ := by
          have hk := norm_complexOrderK_le_exp_neg_half (2*ν) hδ (le_of_not_gt hz)
          exact mul_le_mul (mul_le_mul (orbit_price ell hY ht0 q) hk (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (by dsimp [orbitBound]; positivity)))
            (inv_anti₀ hδ (le_of_not_gt hz)) (inv_nonneg.mpr ht0.le)
            (mul_nonneg (mul_nonneg (norm_nonneg _) (by dsimp [orbitBound]; positivity))
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        _ = _ := by dsimp [C]; ring
  have I (q : Modes) : Integrable (fun t => c ell Y q*transformKernel ν q t) posMeasure :=
    (IE.const_mul (‖c ell Y q‖*C)).mono'
      (measurable_const.mul (transformKernel_measurable ν q)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (dom q))
  refine ⟨I,((absolute_coefficients ell hY).mul_right (C*(∫ t,E t ∂posMeasure))).of_nonneg_of_le
    (fun q => integral_nonneg (fun _ => norm_nonneg _)) ?_⟩
  intro q
  have H := integral_mono_ae (I q).norm (IE.const_mul (‖c ell Y q‖*C))
    ((ae_restrict_mem measurableSet_Ioi).mono (dom q))
  simpa only [integral_const_mul,mul_assoc] using H

theorem transform_reconstruction (ell : D4 → ℤ) {Y : ℝ} (hY : 0<Y) (ν : ℂ) :
    HasSum (fun q : Modes => c ell Y q*kTransform ν (orbit q)) (kTransform ν (spectralTest ell Y)) := by
  obtain ⟨I,S⟩ := transform_mass ell hY ν
  let F := fun q : Modes => fun t : ℝ => c ell Y q*transformKernel ν q t
  have E (q : Modes) : c ell Y q*kTransform ν (orbit q) = ∫ t,F q t ∂posMeasure := by
    dsimp only [kTransform,F,transformKernel]
    rw [integral_const_mul]
  have H : Summable (fun q : Modes => ∫ t,F q t ∂posMeasure) :=
    S.of_norm_bounded (fun q => norm_integral_le_integral_norm _)
  simp_rw [E]
  apply H.hasSum_iff.mpr
  rw [integral_tsum_of_summable_integral_norm I S]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have a := ((orbit_reconstruction ell hY ht).mul_left (complexOrderK (2*ν) t)).mul_right ((t:ℂ)⁻¹)
  convert a.tsum_eq using 1
  · apply tsum_congr; intro q; dsimp [F,transformKernel]; ring
  · rfl

end ImbalancedChen.Part3.PrescribedTensorBesselGeometry20261112
end
