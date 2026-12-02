import ImbalancedChen.Part3ActualOppositeBruhatCoordinates
import ImbalancedChen.Part3ActualCompactBruhatKernel

/-! Absolute three-variable integrability of the original opposite-sign
test and of its two-probe hyperbolic coordinates. -/
namespace ImbalancedChen.Part3.ActualOppositeBruhatMass20261112

noncomputable section
open Set Filter MeasureTheory Complex
open scoped ENNReal
open ActualOppositeBruhatCoordinates20261112
open ActualOppositeKProduct20261112 (norm_oscillation)
open ActualMarkedBruhatTest20261112 ActualCompactBruhatKernel20261025a
open ComplexOrderKBridgeSourceOnly
open ImbalancedChen.Part3.ComplexOrderKEntire20261025a
open CompactCuspGeometricFubini20261025a
open P3Period64NativeReconstructionSourceOnly (e)

abbrev grid : Measure (ℝ × ℝ × ℝ) := posMeasure.prod ((volume : Measure ℝ).prod posMeasure)

private theorem k_decay (ν : ℂ) {δ : ℝ} (hδ : 0<δ) :
    ∃ M : ℝ, 0≤M ∧ ∀ c : ℝ,δ≤c → ∀ v : ℝ,
      ‖complexOrderK ν (c*Real.cosh v)‖ ≤ M*Real.exp (-(δ/2)*Real.cosh v) := by
  let M := Real.exp (2 * (|ν.re| + 1)^2 / (δ/2))
  refine ⟨M, Real.exp_nonneg _, ?_⟩
  intro c hc v
  have hv := Real.one_le_cosh v
  have hc0 := hδ.le.trans hc
  have h_arg : δ ≤ c*Real.cosh v := hc.trans (le_mul_of_one_le_right hc0 hv)
  refine (norm_complexOrderK_le_exp_neg_half ν hδ h_arg).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hc (Real.cosh_pos v).le]

private theorem integrable_exp_cosh {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun v : ℝ => Real.exp (-(δ/2)*Real.cosh v)) := by
  let f := fun v : ℝ => Real.exp (-(δ/2)*Real.cosh v)
  let M := Real.exp (2 * (0 + 1)^2 / (δ/2))
  have h : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ioi 0) := by
    simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
  have hD : IntegrableOn (fun v : ℝ => M * Real.exp (-v)) (Ioi 0) := h.const_mul M
  have hpos : IntegrableOn f (Ioi 0) := by
    apply hD.mono' (by unfold f; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have h := real_cosh_strip_envelope (a := δ/2) (q := δ/2) (R := 0) (x := 0)
      (half_pos hδ) le_rfl (by simp) (le_of_lt hv)
    simpa [f, M, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using h
  have hexp : IntegrableOn (fun v : ℝ => Real.exp v) (Iic 0) := by
    simpa only [one_mul] using (integrableOn_exp_mul_Iic (a := 1) (by norm_num) 0)
  have hDneg : IntegrableOn (fun v : ℝ => M * Real.exp v) (Iic 0) :=
    hexp.const_mul M
  have hneg : IntegrableOn f (Iic 0) := by
    apply hDneg.mono' (by unfold f; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with v hv
    have h := real_cosh_strip_envelope (a := δ/2) (q := δ/2) (R := 0) (x := 0)
      (half_pos hδ) le_rfl (by simp) (neg_nonneg.mpr hv)
    simpa [f, M, Real.cosh_neg, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using h
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hneg, hpos⟩

private theorem amp_bound {l a : ℝ} (hl : 0<l) (h : l≤a) :
    0≤amp a ∧ amp a≤(l*Real.sqrt l)⁻¹ := by
  have ha := hl.trans_le h
  have hs := Real.sqrt_pos.mpr ha
  have asq := Real.sq_sqrt ha.le
  have eqn : amp a=(a*Real.sqrt a)⁻¹ := by
    unfold amp
    field_simp [ha.ne',hs.ne']; nlinarith
  rw [eqn]
  exact ⟨by positivity,inv_anti₀ (mul_pos hl (Real.sqrt_pos.mpr hl))
    (mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) ha.le)⟩

theorem raw_measurable (ν : ℂ) (ψ φ : ℝ → ℂ) (hψ : Continuous ψ) (hφ : Continuous φ) :
    Measurable (fun p : ℝ × ℝ × ℝ => raw ν ψ φ p.1 p.2.1 p.2.2) := by
  have hk := k_measurable (2*ν)
  unfold raw orbitTestKernel radialWeight e
  fun_prop

theorem trans_measurable (ν : ℂ) (ψ φ : ℝ → ℂ) (hψ : Continuous ψ) (hφ : Continuous φ) :
    Measurable (fun p : ℝ × ℝ × ℝ => transformed ν ψ φ p.1 p.2.1 p.2.2) := by
  have hk := k_measurable (2*ν)
  unfold transformed amp ActualOppositeKProduct20261112.oscillation
  fun_prop

theorem trans_integrable (ν : ℂ) (ψ φ : ℝ → ℂ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hpψ : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hpφ : tsupport φ ⊆ Ioi (0 : ℝ)) :
    Integrable (fun p : ℝ × ℝ × ℝ => transformed ν ψ φ p.1 p.2.1 p.2.2) grid := by
  obtain ⟨l,hl,L⟩ := radial_support_positive_floor ψ hcψ hpψ
  obtain ⟨m,hm,M⟩ := radial_support_positive_floor φ hcφ hpφ
  let δ := 4*Real.pi*Real.sqrt (l*m)
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,KC⟩ := k_decay (2*ν) hδ
  let A := (l*Real.sqrt l)⁻¹
  let B := (m*Real.sqrt m)⁻¹
  let g := fun v => Real.exp (-(δ/2)*Real.cosh v)
  have hg : Integrable g := integrable_exp_cosh hδ
  have U : Integrable (fun a => ‖ψ a‖) posMeasure := (hψ.norm.integrable_of_hasCompactSupport hcψ.norm).integrableOn
  have V : Integrable (fun b => ‖φ b‖) posMeasure := (hφ.norm.integrable_of_hasCompactSupport hcφ.norm).integrableOn
  apply ((U.mul_prod (hg.mul_prod V)).const_mul ((A*B/2)*C)).mono'
    (trans_measurable ν ψ φ hψ hφ).aestronglyMeasurable
  apply ae_of_all
  rintro ⟨a,v,b⟩
  change ‖transformed ν ψ φ a v b‖≤(A*B/2*C)*(‖ψ a‖*(g v*‖φ b‖))
  by_cases za : ψ a=0
  · simp [transformed,za]
  by_cases zb : φ b=0
  · simp [transformed,zb]
  have hA := amp_bound hl (L a za)
  have hB := amp_bound hm (M b zb)
  have sc : δ≤4*Real.pi*Real.sqrt (a*b) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul (L a za) (M b zb) hm.le (hl.trans_le (L a za)).le))
      (by positivity)
  have bound := KC _ sc v
  have hAmp : 0 ≤ amp a * amp b / 2 :=
    div_nonneg (mul_nonneg hA.1 hB.1) (by norm_num)
  have hAB : 0 ≤ A * B / 2 := by
    dsimp [A, B]
    positivity
  have hAmple : amp a * amp b / 2 ≤ A * B / 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul hA.2 hB.2 hB.1 (by dsimp [A]; positivity)) (by norm_num)
  have hNorm : 0 ≤ ‖ψ a‖ * ‖φ b‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ = (amp a * amp b / 2) * (‖ψ a‖ * ‖φ b‖) *
        ‖complexOrderK (2 * ν) (4 * Real.pi * Real.sqrt (a*b) * Real.cosh v)‖ := by
      simp only [transformed, norm_mul, Complex.norm_real, Real.norm_of_nonneg hAmp,
        norm_oscillation, one_mul, norm_star]
    _ ≤ (A*B/2)*(‖ψ a‖*‖φ b‖)*(C*g v) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hAmple hNorm) bound (norm_nonneg _)
        (mul_nonneg hAB hNorm)
    _ = _ := by ring

private theorem nested_mass (F : ℝ × ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p,F p ∂grid) = ∫⁻ a,∫⁻ x : ℝ,∫⁻ q,F (a,x,q) ∂posMeasure ∂volume ∂posMeasure := by
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro a
  exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable

theorem raw_integrable (ν : ℂ) (ψ φ : ℝ → ℂ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hpψ : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hpφ : tsupport φ ⊆ Ioi (0 : ℝ)) :
    Integrable (fun p : ℝ × ℝ × ℝ => raw ν ψ φ p.1 p.2.1 p.2.2) grid := by
  have mr := raw_measurable ν ψ φ hψ hφ
  have mt := trans_measurable ν ψ φ hψ hφ
  have H := (trans_integrable ν ψ φ hψ hcψ hpψ hφ hcφ hpφ).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm,nested_mass _ mt.enorm] at H
  refine ⟨mr.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [nested_mass _ mr.enorm]
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) H
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  exact change_mass ν ψ φ ha

def reversal : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
  MeasurableEquiv.prodAssoc.symm |>.trans MeasurableEquiv.prodComm |>.trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm)

theorem reversal_preserves : MeasurePreserving reversal grid grid := by
  have E := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc posMeasure (volume : Measure ℝ) posMeasure)
  exact ((MeasurePreserving.id posMeasure).prod (Measure.measurePreserving_swap (μ := posMeasure) (ν := (volume : Measure ℝ)))).comp
    ((Measure.measurePreserving_swap (μ := posMeasure.prod (volume : Measure ℝ)) (ν := posMeasure)).comp E)

theorem nested (F : ℝ × ℝ × ℝ → ℂ) (hF : Integrable F grid) :
    (∫ p,F p ∂grid) = ∫ a,∫ x : ℝ,∫ q,F (a,x,q) ∂posMeasure ∂volume ∂posMeasure := by
  rw [integral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with a ha
  exact integral_prod _ ha

end
end ImbalancedChen.Part3.ActualOppositeBruhatMass20261112
