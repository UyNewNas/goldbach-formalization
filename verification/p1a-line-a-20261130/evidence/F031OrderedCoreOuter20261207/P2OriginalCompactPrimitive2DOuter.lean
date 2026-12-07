import ImbalancedChen.P2OriginalCompactPrimitive2DLogMoments

/-! Actual outer logarithmic mass for the original compact 2D producer.
Use the already verified boxProbability and the actual physical z coordinate,
without treating the two coordinates of an ordered triangle as independent. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DOuter
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DLogMoments
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2D
open OriginalThirdBoxMomentsSourceOnly
open OriginalU2CoupledRecurrenceSourceOnly
open OriginalThirdCompactPartitionSourceOnly

def axis (R : Rect) (i : Fin 3) : Measure ℝ :=
  volume.restrict (Icc (lower R i) (upperPoint R i))

def xyMeasure (R : Rect) : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun j => axis R ((2:Fin 3).succAbove j))

/-- Fubini on the actual Fin 3 physical box, separating z. -/
theorem box_fubini_z (R : Rect) (g : BoxPoint→ℝ)
    (hi : IntegrableOn g (Icc (lower R) (upperPoint R))) :
    (∫ t in Icc (lower R) (upperPoint R), g t) =
      ∫ z in Icc (R.z0:ℝ) (R.z1:ℝ),
        ∫ u : Fin 2→ℝ, g (![u 0,u 1,z]) ∂xyMeasure R := by
  let μ := axis R
  let (i : Fin 3) : SigmaFinite (μ i) := by dsimp [μ,axis]; infer_instance
  let : SigmaFinite (xyMeasure R) := by unfold xyMeasure axis; infer_instance
  have hμ : volume.restrict (Icc (lower R) (upperPoint R)) = Measure.pi μ := by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    rfl
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hm : MeasurePreserving e (Measure.pi μ) ((μ 2).prod (xyMeasure R)) :=
    measurePreserving_piFinSuccAbove μ 2
  have he := hm.symm e
  have hI : Integrable (g ∘ e.symm) ((μ 2).prod (xyMeasure R)) :=
    (he.integrable_comp_emb e.symm.measurableEmbedding).2 (by rw [← hμ]; exact hi)
  have heq (z : ℝ) (u : Fin 2→ℝ) : e.symm (z,u)=![u 0,u 1,z] := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  rw [hμ,← he.integral_comp' g]
  change (∫ x, (g ∘ e.symm) x ∂(μ 2).prod (xyMeasure R)) = _
  rw [integral_prod _ hI]
  change (∫ z, ∫ u, g (e.symm (z,u)) ∂xyMeasure R ∂axis R 2)=_
  simp only [heq]
  rfl

def logX (R : Rect) : ℝ := Real.log ((R.x1:ℝ)/(R.x0:ℝ))
def logY (R : Rect) : ℝ := Real.log ((R.y1:ℝ)/(R.y0:ℝ))

private theorem z_mass (R : Rect)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    (∫ z in Icc (R.z0:ℝ) (R.z1:ℝ), 1/z^2) =
      zMass (R.z0:ℝ) (R.z1:ℝ) := by
  have ha : 0<(R.z0:ℝ) := hp 2
  have hab : (R.z0:ℝ)≤(R.z1:ℝ) := (hw 2).le
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have heq : (fun x : ℝ => 1/x^2) = (fun x => x^(-2:ℤ)) := by
    funext x
    simp [zpow_neg, one_div]
  rw [heq, integral_zpow (Or.inr ⟨by norm_num,
    notMem_uIcc_of_lt ha (ha.trans_le hab)⟩)]
  unfold zMass
  norm_num [zpow_neg,zpow_natCast]
  field_simp [ha.ne', (ha.trans_le hab).ne']
  ring

private theorem weight_continuous (R : Rect) (hp : ∀i,0<lower R i) :
    ContinuousOn boxWeight (Icc (lower R) (upperPoint R)) := by
  have hcoord (i : Fin 3) : ContinuousOn (fun t : BoxPoint=>t i) (Icc (lower R) (upperPoint R)) :=
    (continuous_apply i).continuousOn
  have hn (i : Fin 3) (t : BoxPoint) (ht : t∈Icc (lower R) (upperPoint R)) : t i≠0 :=
    ((hp i).trans_le (ht.1 i)).ne'
  exact ((continuousOn_const.div (hcoord 0) (hn 0)).mul
    (continuousOn_const.div (hcoord 1) (hn 1))).mul
    (continuousOn_const.div ((hcoord 2).pow 2) (fun t ht=>pow_ne_zero 2 (hn 2 t ht)))

/-- The unused z component of the old probability measure cancels
exactly. This is the actual product dx/x dy/y normalization. -/
theorem xy_mean_mass (R : Rect)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (g : ℝ→ℝ→ℝ) (hc : Continuous (fun t : BoxPoint=>g (t 0) (t 1))) :
    (∫ u : Fin 2→ℝ, (1/u 0)*(1/u 1)*g (u 0) (u 1) ∂xyMeasure R) =
      logX R*logY R*(∫ t : BoxPoint, g (t 0) (t 1) ∂probability R) := by
  let a := lower R
  let b := upperPoint R
  have hi : IntegrableOn (fun t : BoxPoint=>boxWeight t*g (t 0) (t 1)) (Icc a b) :=
    ((weight_continuous R hp).mul hc.continuousOn).integrableOn_compact isCompact_Icc
  have hf := box_fubini_z R _ hi
  let J := ∫ u : Fin 2→ℝ, (1/u 0)*(1/u 1)*g (u 0) (u 1) ∂xyMeasure R
  have he : (∫ t in Icc a b, boxWeight t*g (t 0) (t 1)) =
      zMass (R.z0:ℝ) (R.z1:ℝ)*J := by
    rw [hf]
    calc
      _ = ∫ z in Icc (R.z0:ℝ) (R.z1:ℝ), (1/z^2)*J := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro z _
        dsimp only
        unfold J
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with u
        simp only [boxWeight,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
        ring
      _ = _ := by rw [integral_mul_const,z_mass R hp hw]
  have hm := integral_boxProbability a b hp hw (fun t=>g (t 0) (t 1))
  change (∫ t, g (t 0) (t 1) ∂probability R)=_ at hm
  rw [he] at hm
  have hzpos : 0<zMass (R.z0:ℝ) (R.z1:ℝ) := by
    unfold zMass
    exact div_pos (sub_pos.mpr (hw 2)) (mul_pos (hp 2) ((hp 2).trans (hw 2)))
  have hxpos : 0<logX R := Real.log_pos ((one_lt_div (hp 0)).2 (hw 0))
  have hypos : 0<logY R := Real.log_pos ((one_lt_div (hp 1)).2 (hw 1))
  have hbmass : boxMass a b=logX R*logY R*zMass (R.z0:ℝ) (R.z1:ℝ) := rfl
  rw [hbmass] at hm
  rw [hm]
  change J=_
  field_simp [hxpos.ne',hypos.ne',hzpos.ne']

/-- The exact rectangular proxy, in physical (x,y,z) coordinates. -/
def proxyKernel (p : Plane) (t : BoxPoint) : ℝ :=
  4*boxWeight t*proxyGap p (t 0) (t 1) (t 2)⁻¹

private theorem gap_continuous (p : Plane) :
    Continuous (fun t : BoxPoint => proxyGap p (t 0) (t 1) (t 2)) := by
  unfold proxyGap proxyNew proxyOld oldCoeff
  exact (continuous_actualExtendedThirdLowerFactor.comp
    (((continuous_const.sub (continuous_apply 0)).sub (continuous_apply 1)).mul
      (continuous_apply 2) |>.sub continuous_const)).sub
    (continuous_actualExtendedThirdLowerFactor.comp
      (((continuous_const.add (continuous_const.mul (continuous_apply 0))).add
        (continuous_const.mul (continuous_apply 1))).mul (continuous_apply 2) |>.add
          continuous_const))

private theorem proxyKernel_continuousOn (R : Rect) (p : Plane)
    (hp : ∀i,0<lower R i) :
    ContinuousOn (proxyKernel p) (Icc (lower R) (upperPoint R)) := by
  have h0 : ContinuousOn (fun t : BoxPoint=>t 0) (Icc (lower R) (upperPoint R)) :=
    (continuous_apply 0).continuousOn
  have h1 : ContinuousOn (fun t : BoxPoint=>t 1) (Icc (lower R) (upperPoint R)) :=
    (continuous_apply 1).continuousOn
  have h2 : ContinuousOn (fun t : BoxPoint=>t 2) (Icc (lower R) (upperPoint R)) :=
    (continuous_apply 2).continuousOn
  have hinv := h2.inv₀ (fun t ht=>((hp 2).trans_le (ht.1 2)).ne')
  have he : ContinuousOn (fun t : BoxPoint=> (![t 0,t 1,(t 2)⁻¹] : BoxPoint))
      (Icc (lower R) (upperPoint R)) := by
    apply continuousOn_pi.2
    intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact hinv
  have hg := (gap_continuous p).comp_continuousOn he
  exact (continuousOn_const.mul (weight_continuous R hp)).mul hg

private theorem factor_abs_le_half (s : ℝ) : ‖fbar s‖≤1/2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (actualExtendedThirdLowerFactor_nonneg s)]
  by_cases hs : 2≤s
  · rw [←lower_eq_actual hs]
    exact (lower_le_upper hs).trans (upper_le_half hs)
  · rw [actualExtendedThirdLowerFactor_of_le_two (le_of_not_ge hs)]
    norm_num

def avgGap (R : Rect) (p : Plane) (r : ℝ) : ℝ :=
  ∫ t : BoxPoint, proxyGap p (t 0) (t 1) r ∂probability R

private theorem gap_fixed_cont (p : Plane) (r : ℝ) :
    Continuous (fun t : BoxPoint=>proxyGap p (t 0) (t 1) r) := by
  unfold proxyGap
  apply Continuous.sub
  · apply continuous_actualExtendedThirdLowerFactor.comp
    unfold proxyNew
    fun_prop
  · apply continuous_actualExtendedThirdLowerFactor.comp
    unfold proxyOld oldCoeff
    fun_prop

private theorem avgGap_eq (R : Rect) (p : Plane) (r : ℝ)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    avgGap R p r=newAvg R r-oldAvg R p r := by
  have hn : Continuous (fun t : BoxPoint=>fbar (proxyNew (t 0) (t 1) r)) := by
    apply continuous_actualExtendedThirdLowerFactor.comp
    unfold proxyNew
    fun_prop
  have ho : Continuous (fun t : BoxPoint=>fbar (proxyOld p (t 0) (t 1) r)) := by
    apply continuous_actualExtendedThirdLowerFactor.comp
    unfold proxyOld oldCoeff
    fun_prop
  unfold avgGap proxyGap newAvg oldAvg
  exact integral_sub
    (integrable_boxProbability_of_continuousOn _ _ hp hw hn.continuousOn)
    (integrable_boxProbability_of_continuousOn _ _ hp hw ho.continuousOn)

private theorem continuous_avgGap (R : Rect) (p : Plane)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    Continuous (avgGap R p) := by
  let : IsProbabilityMeasure (probability R) := boxProbability_isProbability _ _ hp hw
  unfold avgGap
  apply continuous_of_dominated (bound := fun _ : BoxPoint=>(1:ℝ))
  · intro r
    exact (gap_fixed_cont p r).aestronglyMeasurable
  · intro r
    exact Filter.Eventually.of_forall (fun t=>by
      unfold proxyGap
      have hn := factor_abs_le_half (proxyNew (t 0) (t 1) r)
      have ho := factor_abs_le_half (proxyOld p (t 0) (t 1) r)
      exact (norm_sub_le _ _).trans (by linarith only [hn,ho]))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun t=>by
      unfold proxyGap proxyNew proxyOld
      exact (continuous_actualExtendedThirdLowerFactor.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).sub
        (continuous_actualExtendedThirdLowerFactor.comp
          ((continuous_const.mul continuous_id).add continuous_const)))

/-- Physical Fubini and reciprocal substitution: the same x,y logarithmic
mass multiplies the already checked core proxy mean. -/
theorem proxyKernel_integral_eq (R : Rect) (p : Plane)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i) :
    (∫ t in Icc (lower R) (upperPoint R), proxyKernel p t) =
      4*logX R*logY R*(∫ r in (left R:ℝ)..(right R:ℝ), newAvg R r-oldAvg R p r) := by
  have hi := (proxyKernel_continuousOn R p hp).integrableOn_compact
    (μ := (volume : Measure BoxPoint)) isCompact_Icc
  rw [box_fubini_z R _ hi]
  have he : (∫ z in Icc (R.z0:ℝ) (R.z1:ℝ),
      ∫ u : Fin 2→ℝ, proxyKernel p ![u 0,u 1,z] ∂xyMeasure R)=
      ∫ z in Icc (R.z0:ℝ) (R.z1:ℝ),
        (4*logX R*logY R)*(avgGap R p z⁻¹/z^2) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro z _
    dsimp only
    have hh := xy_mean_mass R hp hw (fun x y=>proxyGap p x y z⁻¹) (gap_fixed_cont p z⁻¹)
    have hq : (∫ u : Fin 2→ℝ, proxyKernel p ![u 0,u 1,z] ∂xyMeasure R)=
        (4/z^2)*(∫ u : Fin 2→ℝ,
          (1/u 0)*(1/u 1)*proxyGap p (u 0) (u 1) z⁻¹ ∂xyMeasure R) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      simp only [proxyKernel,boxWeight,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
      ring
    rw [hq,hh]
    change (4/z^2)*(logX R*logY R*avgGap R p z⁻¹)=_
    ring
  rw [he,integral_const_mul]
  have hz0 : (0:ℝ)<(R.z0:ℝ) := hp 2
  have hzz : (R.z0:ℝ)≤(R.z1:ℝ) := (hw 2).le
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hzz]
  have hs := compact_inner_reciprocal_substitution (avgGap R p)
    (continuous_avgGap R p hp hw) hz0 hzz 1 0
  simp only [one_div,one_mul,add_zero] at hs
  rw [hs]
  simp only [left,right,Rat.cast_inv,avgGap_eq R p _ hp hw]

/-- Exact original core physical proxy bound; no assumption on the four
logarithmic moments survives. -/
theorem core_proxy_physical_sound (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (hcore : (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (hx : logGuard R.x0 R.x1) (hy : logGuard R.y0 R.y1) :
    (∫ t in Icc (lower R) (upperPoint R), proxyKernel p t) ≤
      4*logX R*logY R*q80 (actualCoreCharge R p) := by
  rw [proxyKernel_integral_eq R p hp hw]
  have hxpos : 0<logX R := Real.log_pos ((one_lt_div (hp 0)).2 (hw 0))
  have hypos : 0<logY R := Real.log_pos ((one_lt_div (hp 1)).2 (hw 1))
  exact mul_le_mul_of_nonneg_left (actual_core_proxy_mean_sound R p w hc hp hw hcore hx hy)
    (by positivity)

/-- The actual ordered kernel is dominated by the proxy only on its
physical ordered domain; no off-domain extension is assumed here. -/
theorem actual_kernel_le_proxy (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i)
    {t : BoxPoint} (ht : t∈Icc (lower R) (upperPoint R))
    (hzy : t 2≤t 1) (hyx : t 1≤t 0) :
    compactKernel t≤proxyKernel p t := by
  have hx := (hp 0).trans_le (ht.1 0)
  have hy := (hp 1).trans_le (ht.1 1)
  have hz := (hp 2).trans_le (ht.1 2)
  have hr : inRect R (t 0) (t 1) (t 2) :=
    ⟨⟨ht.1 0,ht.2 0⟩,⟨ht.1 1,ht.2 1⟩,⟨ht.1 2,ht.2 2⟩⟩
  have hcap := cap_sound R p w hc hr hz.le hzy hyx
  have hn : proxyNew (t 0) (t 1) (t 2)⁻¹ =
      (thirdPrefixTheta-t 0-t 1-t 2)/t 2 := by
    unfold proxyNew
    field_simp [hz.ne']
  have ho : proxyOld p (t 0) (t 1) (t 2)⁻¹ =
      (value p (t 0) (t 1) (t 2)-t 0-t 1-t 2)/t 2 := by
    unfold proxyOld oldCoeff C0 value
    push_cast
    field_simp [hz.ne']
    ring
  have hm : fbar (proxyOld p (t 0) (t 1) (t 2)⁻¹)≤
      fbar ((actualExtendedThirdBufferedCap 0 (t 0) (t 1) (t 2)-t 0-t 1-t 2)/t 2) := by
    rw [ho]
    apply monotone_actualExtendedThirdLowerFactor
    apply div_le_div_of_nonneg_right _ hz.le
    linarith only [hcap]
  have hscale : 0≤4*boxWeight t := by
    unfold boxWeight
    positivity
  have hg := mul_le_mul_of_nonneg_left
    (sub_le_sub_left hm (fbar (proxyNew (t 0) (t 1) (t 2)⁻¹))) hscale
  unfold proxyKernel proxyGap
  rw [hn] at hg ⊢
  have he : compactKernel t=4*boxWeight t*
      (fbar ((thirdPrefixTheta-t 0-t 1-t 2)/t 2)-
       fbar ((actualExtendedThirdBufferedCap 0 (t 0) (t 1) (t 2)-t 0-t 1-t 2)/t 2)) := by
    unfold compactKernel actualExtendedThirdOrderedKernel boxWeight
    simp only [mul_zero,sub_zero]
    ring
  rw [he]
  exact hg

/-- Core off-diagonal: the entire rectangle is in the actual ordered
compact region. The physical integral now consumes the core charge. -/
theorem ordered_core_physical_sound (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (hcut : (1:ℝ)/100≤(R.z0:ℝ)) (hrho : (R.x1:ℝ)≤thirdPrefixRho)
    (hyx : (R.y1:ℝ)≤(R.x0:ℝ)) (hzy : (R.z1:ℝ)≤(R.y0:ℝ))
    (hcore : (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (hx : logGuard R.x0 R.x1) (hy : logGuard R.y0 R.y1) :
    (∫ t in compactRegion ∩ Icc (lower R) (upperPoint R), compactKernel t)≤
      4*logX R*logY R*q80 (actualCoreCharge R p) := by
  have hsubset : Icc (lower R) (upperPoint R)⊆compactRegion := by
    intro t ht
    have hz : 0<t 2 := (hp 2).trans_le (ht.1 2)
    have hyx' : t 1≤t 0 := (ht.2 1).trans (hyx.trans (ht.1 0))
    have hzy' : t 2≤t 1 := (ht.2 2).trans (hzy.trans (ht.1 1))
    have hr : t 0≤thirdPrefixRho := (ht.2 0).trans hrho
    have hsum : t 0+t 1+3*t 2≤thirdPrefixTheta := by
      have h0 : t 0≤(R.x1:ℝ) := ht.2 0
      have h1 : t 1≤(R.y1:ℝ) := ht.2 1
      have h2 : t 2≤(R.z1:ℝ) := ht.2 2
      linarith only [hcore,h0,h1,h2]
    exact ⟨⟨⟨hz,hzy'.trans (hyx'.trans hr),hzy',hyx',hr⟩,
      by
        change t 0+t 1+3*t 2≤thirdPrefixTheta-2*0
        simpa only [mul_zero,sub_zero] using hsum⟩,hcut.trans (ht.1 2)⟩
  rw [inter_eq_right.mpr hsubset]
  have ha := integrableOn_compactKernel.mono_set hsubset
  have hi := (proxyKernel_continuousOn R p hp).integrableOn_compact
    (μ := (volume : Measure BoxPoint)) isCompact_Icc
  have hm := setIntegral_mono_on ha hi measurableSet_Icc
    (fun t ht => actual_kernel_le_proxy R p w hc hp ht
      ((ht.2 2).trans (hzy.trans (ht.1 1))) ((ht.2 1).trans (hyx.trans (ht.1 0))))
  exact hm.trans (core_proxy_physical_sound R p w hc hp hw hcore hx hy)

/-- The producer rounds once after summing the z pieces, not once per
piece. The caller supplies its actual integer total; diagonal uses 2. -/
def roundedBoxCharge (R : Rect) (diag : Bool) (total : ℤ) : ℤ :=
  Certificates.P2HistoricLogPointInterpreter.ceilDiv
    (total*(logWidth R.x0 R.x1).hi*(logWidth R.y0 R.y1).hi*(if diag then 2 else 4))
    ((2:ℤ)^80*(2:ℤ)^80)

theorem outer_rounding_sound (R : Rect) (diag : Bool) (total : ℤ)
    (hp : ∀i,0<lower R i) (hw : ∀i,lower R i<upperPoint R i)
    (ht : 0≤total) :
    (if diag then (2:ℝ) else 4)*logX R*logY R*q80 total≤
      q80 (roundedBoxCharge R diag total) := by
  have hx0 : 0<R.x0 := by exact_mod_cast (show (0:ℝ)<(R.x0:ℝ) from hp 0)
  have hx1 : R.x0≤R.x1 := by exact_mod_cast (show (R.x0:ℝ)≤(R.x1:ℝ) from (hw 0).le)
  have hy0 : 0<R.y0 := by exact_mod_cast (show (0:ℝ)<(R.y0:ℝ) from hp 1)
  have hy1 : R.y0≤R.y1 := by exact_mod_cast (show (R.y0:ℝ)≤(R.y1:ℝ) from (hw 1).le)
  have hx := (logWidth_sound R.x0 R.x1 hx0 hx1).2
  have hy := (logWidth_sound R.y0 R.y1 hy0 hy1).2
  change logX R≤q80 (logWidth R.x0 R.x1).hi at hx
  change logY R≤q80 (logWidth R.y0 R.y1).hi at hy
  have hxp : 0≤logX R := (Real.log_pos ((one_lt_div (hp 0)).2 (hw 0))).le
  have hyp : 0≤logY R := (Real.log_pos ((one_lt_div (hp 1)).2 (hw 1))).le
  have htR : 0≤q80 total := by
    unfold q80
    exact div_nonneg (by exact_mod_cast ht) (by positivity)
  have hm := mul_le_mul hx hy hyp (hxp.trans hx)
  have hmul := mul_le_mul_of_nonneg_right hm htR
  let k : ℤ := if diag then 2 else 4
  have hk : 0≤(k:ℝ) := by cases diag <;> norm_num [k]
  have hke : (if diag then (2:ℝ) else 4)=(k:ℝ) := by cases diag <;> norm_num [k]
  let n : ℤ := total*(logWidth R.x0 R.x1).hi*(logWidth R.y0 R.y1).hi*k
  let d : ℤ := (2:ℤ)^80*(2:ℤ)^80
  have hd : 0<d := by unfold d; positivity
  have hceil := Certificates.P2HistoricLogPointInterpreter.real_le_ceilDiv n d hd
  rw [hke]
  calc
    _ = (k:ℝ)*(logX R*logY R*q80 total) := by ring
    _ ≤ (k:ℝ)*(q80 (logWidth R.x0 R.x1).hi*q80 (logWidth R.y0 R.y1).hi*q80 total) :=
      mul_le_mul_of_nonneg_left hmul hk
    _ = (n:ℝ)/(d:ℝ)/(2:ℝ)^80 := by
      unfold n d q80
      push_cast
      ring
    _ ≤ q80 (roundedBoxCharge R diag total) := by
      unfold q80 roundedBoxCharge
      exact div_le_div_of_nonneg_right hceil (by positivity)

end
end ImbalancedChen.P2OriginalCompactPrimitive2DOuter

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DOuter.box_fubini_z
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DOuter.xy_mean_mass

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DOuter.proxyKernel_integral_eq
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DOuter.core_proxy_physical_sound

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DOuter.ordered_core_physical_sound
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DOuter.outer_rounding_sound
