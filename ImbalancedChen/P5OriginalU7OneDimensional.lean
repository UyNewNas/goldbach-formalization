import ImbalancedChen.P5U7OriginalOmegaIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact reduction of the original U7 Buchstab triangle to one variable.
The substitution v = u/(1-t) separates the original two-dimensional
kernel; reversing the integration order preserves its entire support. -/
namespace ImbalancedChen.P5OriginalU7OneDimensional

open Set MeasureTheory LiLiuPrereqBuchstab

noncomputable section

private def tRange : Set ℝ := Icc (59/250) (1/3)
private def vRange : Set ℝ := Icc (59/191) (1/2)
private def profile (v : ℝ) : ℝ := buchstab ((1-v)/v) / v^2
private def density (p : ℝ × ℝ) : ℝ := (1/(p.1*(1-p.1)))*profile p.2
private def gate : Set (ℝ × ℝ) := {p | p.1*(1+p.2) ≤ p.2}

private theorem t_pos {t : ℝ} (ht : t ∈ tRange) : 0 < t := by
  have h := ht.1
  norm_num [tRange] at h ⊢
  linarith

private theorem t_lt_one {t : ℝ} (ht : t ∈ tRange) : t < 1 := by
  have h := ht.2
  norm_num [tRange] at h ⊢
  linarith

private theorem row_bounds {t : ℝ} (ht : t ∈ tRange) :
    (59/191:ℝ) ≤ t/(1-t) ∧ t/(1-t) ≤ 1/2 := by
  have ht1 := t_lt_one ht
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr ht1)).mpr
    have h := ht.1
    norm_num [tRange] at h ⊢
    linarith
  · apply (div_le_iff₀ (sub_pos.mpr ht1)).mpr
    have h := ht.2
    norm_num [tRange] at h ⊢
    linarith

private theorem column_bounds {v : ℝ} (hv : v ∈ vRange) :
    (59/250:ℝ) ≤ v/(1+v) ∧ v/(1+v) ≤ 1/3 := by
  have h1 : (0:ℝ) < 1+v := by
    have h := hv.1
    norm_num [vRange] at h ⊢
    linarith
  constructor
  · apply (le_div_iff₀ h1).mpr
    have h := hv.1
    norm_num [vRange] at h ⊢
    linarith
  · apply (div_le_iff₀ h1).mpr
    have h := hv.2
    norm_num [vRange] at h ⊢
    linarith

/-- The original row changes scale without altering the Buchstab argument. -/
private theorem row_eq {t : ℝ} (ht : t ∈ tRange) :
    (∫ u in t..((1-t)/2), p5U7OmegaKernel 1 t u) =
      ∫ v in t/(1-t)..(1/2:ℝ), density (t,v) := by
  have hc : 0 < 1-t := sub_pos.mpr (t_lt_one ht)
  have ht0 := t_pos ht
  have he : (1-t)*(t/(1-t)) = t := by field_simp
  have hs := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u => p5U7OmegaKernel 1 t u)
    (a := t/(1-t)) (b := (1/2:ℝ)) (1-t)
  simp only [smul_eq_mul, he] at hs
  rw [show (1-t)*(1/2:ℝ) = (1-t)/2 by ring] at hs
  rw [← hs, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le (row_bounds ht).2] at hv
  have hv0 : 0 < v := (div_pos ht0 hc).trans_le hv.1
  have harg : p5U7OmegaArgument t ((1-t)*v) = (1-v)/v := by
    unfold p5U7OmegaArgument
    field_simp [hc.ne', hv0.ne']
  simp only [p5U7OmegaKernel, harg]
  unfold density profile
  field_simp [hc.ne', hv0.ne', ht0.ne']

private theorem gate_measurable : MeasurableSet gate := by
  exact (isClosed_le (continuous_fst.mul (continuous_const.add continuous_snd))
    continuous_snd).measurableSet

private theorem density_continuousOn : ContinuousOn density (tRange ×ˢ vRange) := by
  have ht : ∀ p ∈ tRange ×ˢ vRange, p.1*(1-p.1) ≠ 0 :=
    fun p hp => mul_ne_zero (t_pos hp.1).ne' (sub_pos.mpr (t_lt_one hp.1)).ne'
  have hv : ∀ p ∈ tRange ×ˢ vRange, p.2 ≠ 0 := by
    intro p hp
    have h := hp.2.1
    norm_num [vRange] at h
    exact ne_of_gt (by linarith)
  have hc : ContinuousOn (fun p : ℝ × ℝ => (1-p.2)/p.2) (tRange ×ˢ vRange) :=
    (continuous_const.sub continuous_snd).continuousOn.div continuous_snd.continuousOn hv
  unfold density profile
  exact (continuousOn_const.div
      (continuous_fst.mul (continuous_const.sub continuous_fst)).continuousOn ht).mul
    ((continuous_buchstab.comp_continuousOn hc).div
      (continuous_snd.pow 2).continuousOn (fun p hp => pow_ne_zero _ (hv p hp)))

private theorem row_indicator {t : ℝ} (ht : t ∈ tRange) :
    (∫ v in vRange, gate.indicator density (t,v)) =
      ∫ v in t/(1-t)..(1/2:ℝ), density (t,v) := by
  have hc : 0 < 1-t := sub_pos.mpr (t_lt_one ht)
  have heq : (fun v => gate.indicator density (t,v)) =
      (Ici (t/(1-t))).indicator (fun v => density (t,v)) := by
    funext v
    have hg : (t,v) ∈ gate ↔ v ∈ Ici (t/(1-t)) := by
      change t*(1+v) ≤ v ↔ t/(1-t) ≤ v
      rw [div_le_iff₀ hc]
      constructor <;> intro h <;> nlinarith only [h]
    by_cases h : (t,v) ∈ gate
    · rw [indicator_of_mem h, indicator_of_mem (hg.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hv => h (hg.mpr hv))]
  rw [heq, setIntegral_indicator measurableSet_Ici]
  have hset : vRange ∩ Ici (t/(1-t)) = Icc (t/(1-t)) (1/2:ℝ) := by
    ext v
    change ((59/191:ℝ) ≤ v ∧ v ≤ 1/2) ∧ t/(1-t) ≤ v ↔ t/(1-t) ≤ v ∧ v ≤ 1/2
    constructor
    · rintro ⟨hv, h⟩
      exact ⟨h,hv.2⟩
    · intro hv
      exact ⟨⟨(row_bounds ht).1.trans hv.1,hv.2⟩,hv.1⟩
  rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (row_bounds ht).2]

private theorem column_indicator {v : ℝ} (hv : v ∈ vRange) :
    (∫ t in tRange, gate.indicator density (t,v)) =
      ∫ t in (59/250:ℝ)..v/(1+v), density (t,v) := by
  have hc : 0 < 1+v := by
    have h := hv.1
    norm_num [vRange] at h ⊢
    linarith
  have heq : (fun t => gate.indicator density (t,v)) =
      (Iic (v/(1+v))).indicator (fun t => density (t,v)) := by
    funext t
    have hg : (t,v) ∈ gate ↔ t ∈ Iic (v/(1+v)) := by
      change t*(1+v) ≤ v ↔ t ≤ v/(1+v)
      exact (le_div_iff₀ hc).symm
    by_cases h : (t,v) ∈ gate
    · rw [indicator_of_mem h, indicator_of_mem (hg.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun ht => h (hg.mpr ht))]
  rw [heq, setIntegral_indicator measurableSet_Iic]
  have hset : tRange ∩ Iic (v/(1+v)) = Icc (59/250:ℝ) (v/(1+v)) := by
    ext t
    change ((59/250:ℝ) ≤ t ∧ t ≤ 1/3) ∧ t ≤ v/(1+v) ↔ (59/250:ℝ) ≤ t ∧ t ≤ v/(1+v)
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht.1,h⟩
    · intro ht
      exact ⟨⟨ht.1,ht.2.trans (column_bounds hv).2⟩,ht.2⟩
  rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (column_bounds hv).1]

/-- The reversed integral has the exact column range t ≤ v/(1+v). -/
theorem reversed_integral :
    p5U7OriginalOmegaIntegral 1 =
      ∫ v in (59/191:ℝ)..(1/2:ℝ), ∫ t in (59/250:ℝ)..v/(1+v), density (t,v) := by
  have hi : IntegrableOn (gate.indicator density) (tRange ×ˢ vRange)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (density_continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).indicator gate_measurable
  have his : Integrable (Function.uncurry (fun t v : ℝ => gate.indicator density (t,v)))
      ((volume.restrict tRange).prod (volume.restrict vRange)) := by
    rw [Measure.prod_restrict]
    exact hi
  calc
    _ = ∫ t in tRange, ∫ v in vRange, gate.indicator density (t,v) := by
      unfold p5U7OriginalOmegaIntegral
      rw [intervalIntegral.integral_of_le (by norm_num : (59/250:ℝ) ≤ 1/3),
        ← integral_Icc_eq_integral_Ioc]
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact (row_eq ht).trans (row_indicator ht).symm
    _ = ∫ v in vRange, ∫ t in tRange, gate.indicator density (t,v) :=
      integral_integral_swap his
    _ = _ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (59/191:ℝ) ≤ 1/2),
        ← integral_Icc_eq_integral_Ioc]
      apply setIntegral_congr_fun measurableSet_Icc
      intro v hv
      exact column_indicator hv

private theorem odds_primitive {v : ℝ} (hv : v ∈ vRange) :
    (∫ t in (59/250:ℝ)..v/(1+v), 1/(t*(1-t))) = Real.log (v*(191/59)) := by
  have hb := column_bounds hv
  have hc : 0 < v := by
    have h := hv.1
    norm_num [vRange] at h
    linarith
  let F := fun t : ℝ => Real.log t - Real.log (1-t)
  have hd : ∀ t ∈ uIcc (59/250:ℝ) (v/(1+v)),
      HasDerivAt F (1/(t*(1-t))) t := by
    intro t ht
    rw [uIcc_of_le hb.1] at ht
    have ht0 : 0 < t := by linarith only [ht.1]
    have ht1 : 0 < 1-t := by linarith only [ht.2,hb.2]
    have hh := (Real.hasDerivAt_log ht0.ne').sub (((hasDerivAt_id t).const_sub 1).log ht1.ne')
    apply hh.congr_deriv
    simp only [id_eq]
    field_simp [ht0.ne', ht1.ne']
    ring
  have hcont : ContinuousOn (fun t : ℝ => 1/(t*(1-t)))
      (Icc (59/250:ℝ) (v/(1+v))) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    intro t ht
    change t*(1-t) ≠ 0
    exact (mul_pos (by linarith only [ht.1]) (by linarith only [ht.2,hb.2])).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcont.intervalIntegrable_of_Icc hb.1)]
  dsimp only [F]
  rw [← Real.log_div (by linarith only [hb.1] : v/(1+v) ≠ 0)
    (by linarith only [hb.2] : 1-v/(1+v) ≠ 0),
    ← Real.log_div (by norm_num : (59/250:ℝ) ≠ 0) (by norm_num : (1-59/250:ℝ) ≠ 0)]
  have he : v/(1+v)/(1-v/(1+v)) = v := by
    have hn : 1+v ≠ 0 := by linarith
    field_simp [hn]
    ring
  rw [he, ← Real.log_div hc.ne' (by norm_num : ((59/250:ℝ)/(1-59/250)) ≠ 0)]
  congr 1
  ring

/-- Literal U7 integral, with the Buchstab branch retained in a single variable. -/
theorem one_dimensional :
    p5U7OriginalOmegaIntegral 1 =
      ∫ v in (59/191:ℝ)..(1/2:ℝ),
        (buchstab ((1-v)/v)/v^2)*Real.log (v*(191/59)) := by
  rw [reversed_integral]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le (by norm_num : (59/191:ℝ) ≤ 1/2)] at hv
  change v ∈ vRange at hv
  change (∫ t in (59/250:ℝ)..v/(1+v), (1/(t*(1-t)))*profile v) = _
  rw [intervalIntegral.integral_mul_const, odds_primitive hv, profile, mul_comm]

end
end ImbalancedChen.P5OriginalU7OneDimensional
