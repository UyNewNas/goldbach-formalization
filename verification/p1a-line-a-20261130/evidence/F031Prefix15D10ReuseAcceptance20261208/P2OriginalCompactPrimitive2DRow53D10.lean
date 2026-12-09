import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10

/-!
F031 only: original source row53, the fifteenth fixed DFS entry.
The original core/fringe source split is not needed by this whole-box
majorant; the actual compact region, kernel and coefficient FOUR remain.
Both fixed logarithm ratios are at most leaf0's ratio, and the physical
reciprocal z width is at most twice its width. Reuse the accepted D10,
leaf0 inner and outer arithmetic, without new point/log/ceil certificates.
Neither old leaf0, row17 nor row13 actual-integral coverage is used.
-/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DRow53D10
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DOuter
open P2OriginalCompactPrimitive2DFringeOuter
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DLeaf0Tail
open P2OriginalCompactPrimitive2DLeaf0TailArithmetic
open OriginalThirdBoxMomentsSourceOnly
open OriginalThirdCompactPartitionSourceOnly

/-- Literal original row53, enclosing its unchanged actual compact leaf. -/
def row53 : Rect :=
  ⟨407/5120,657/6400,1617/102400,221/10240,1/100,221/10240⟩

theorem row53_region :
    leafRegion row53 = compactRegion ∩ Icc (lower row53) (upperPoint row53) := by
  rw [leaf_eq_slab]
  have hz : zmax row53 = (221 : ℚ)/10240 := by norm_num [zmax,row53]
  rw [hz]
  rfl

private theorem row53_pos : ∀ i, 0 < lower row53 i := by
  intro i
  fin_cases i <;> norm_num [lower,row53]

private theorem row53_width : ∀ i, lower row53 i < upperPoint row53 i := by
  intro i
  fin_cases i <;> norm_num [lower,upperPoint,row53]

private theorem row53_cap : check row53 basePlane .base = true := by
  decide +kernel

/-- Fixed ratio comparison; no logarithm value is newly evaluated. -/
private theorem row53_logX_le : logX row53 ≤ logY leaf0 := by
  exact Real.log_le_log (by norm_num [row53]) (by norm_num [row53,leaf0])

private theorem row53_logY_le : logY row53 ≤ logY leaf0 := by
  exact Real.log_le_log (by norm_num [row53]) (by norm_num [row53,leaf0])

/-- The unchanged full physical z width is bounded by twice the old width. -/
private theorem row53_zWidth_le :
    (right row53 : ℝ)-(left row53 : ℝ) ≤
      2*((right leaf0 : ℝ)-(left leaf0 : ℝ)) := by
  norm_num [right,left,row53,leaf0]

/-- The actual proxy difference uses the already accepted D10 point.
The separate z-width comparison is used only in the integral estimate below. -/
private theorem row53_proxy_numeric (t : BoxPoint)
    (ht : t ∈ Icc (lower row53) (upperPoint row53)) :
    0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 1053377669279429 := by
  have hz : (0 : ℝ) < t 2 := (row53_pos 2).trans_le (ht.1 2)
  have hl : (left row53 : ℝ) ≤ (t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2 ≤ (row53.z1 : ℝ) from ht.2 2)
  have hh : (t 2)⁻¹ ≤ (right row53 : ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0 : ℝ) < (row53.z0 : ℝ) from row53_pos 2)
        (show (row53.z0 : ℝ) ≤ t 2 from ht.1 2)
  have ha := proxy_arguments row53 basePlane .base row53_cap
    (by norm_num [row53] : 0 < row53.z0)
    (by norm_num [row53] : row53.z0 ≤ row53.z1)
    (show t 0 ∈ Icc (row53.x0 : ℝ) (row53.x1 : ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1 ∈ Icc (row53.y0 : ℝ) (row53.y1 : ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹ ∈ Icc (left row53 : ℝ) (right row53 : ℝ) from ⟨hl,hh⟩)
  have hA : (0 : ℝ) ≤ (A0 row53 basePlane : ℝ) := by
    norm_num [A0,row53,basePlane]
  have hbase : (10 : ℝ) ≤
      (A0 row53 basePlane : ℝ)*(left row53 : ℝ)+(C0 basePlane : ℝ) := by
    norm_num [A0,C0,left,row53,basePlane]
  have hold : (10 : ℝ) ≤ proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ :=
    hbase.trans ((add_le_add (mul_le_mul_of_nonneg_left hl hA)
      (le_refl (C0 basePlane : ℝ))).trans ha.1)
  have hs2 : (2 : ℝ) ≤ proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ := by
    linarith only [hold]
  have ht2 := hs2.trans ha.2.1
  have hdiff := thirdTailLowerFactor_difference hs2 ha.2.1
  have hanti := antitoneOn_actualSieveGap
    (show (10 : ℝ) ∈ Ici 2 by norm_num)
    (show proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ ∈ Ici 2 from hs2) hold
  have hgap := (div_le_div_of_nonneg_right hanti
    (show (0 : ℝ) ≤ 2*Real.exp Real.eulerMascheroniConstant by positivity)).trans
      OriginalThirdTailActualIdealSourceOnly.actual_d10_le
  have hc : OriginalThirdTailActualIdealSourceOnly.d10 ≤ q80 1053377669279429 := by
    norm_num [OriginalThirdTailActualIdealSourceOnly.d10,q80]
  have hid : proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ =
      thirdTailLowerFactor (proxyNew (t 0) (t 1) (t 2)⁻¹) -
        thirdTailLowerFactor (proxyOld basePlane (t 0) (t 1) (t 2)⁻¹) := by
    change actualExtendedThirdLowerFactor _ - actualExtendedThirdLowerFactor _ = _
    rw [← OriginalU2CoupledRecurrenceSourceOnly.lower_eq_actual ht2,
      ← OriginalU2CoupledRecurrenceSourceOnly.lower_eq_actual hs2]
    rfl
  rw [hid]
  exact ⟨hdiff.1,hdiff.2.trans (hgap.trans hc)⟩

/-- The same actual compact-kernel contribution, bounded through the
full nonnegative box majorant with coefficient4. The old leaf0 theorem
is consumed only at its analytic outer-rounding statement, not as an
inclusion or comparison between the two actual leaf regions. -/
theorem originalRow53_numeric :
    (∫ t in leafRegion row53,compactKernel t) ≤ q80 64502646895657528 := by
  have hmass := integral_boxWeight (lower row53) (upperPoint row53) row53_pos
    (fun i => (row53_width i).le)
  have hW : IntegrableOn boxWeight (Icc (lower row53) (upperPoint row53)) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [hmass] at hzero
    exact (ne_of_gt (boxMass_pos _ _ row53_pos row53_width)) hzero
  have hw (t : BoxPoint) (ht : t ∈ Icc (lower row53) (upperPoint row53)) :
      0 ≤ boxWeight t := by
    have hx := (row53_pos 0).trans_le (ht.1 0)
    have hy := (row53_pos 1).trans_le (ht.1 1)
    have hz := (row53_pos 2).trans_le (ht.1 2)
    unfold boxWeight
    positivity
  let S := compactRegion ∩ Icc (lower row53) (upperPoint row53)
  have hs : MeasurableSet S := measurableSet_compactRegion.inter measurableSet_Icc
  have ha : IntegrableOn compactKernel S :=
    integrableOn_compactKernel.mono_set inter_subset_left
  have hg : IntegrableOn (fun t => 4*boxWeight t*q80 1053377669279429)
      (Icc (lower row53) (upperPoint row53)) :=
    (hW.const_mul 4).mul_const (q80 1053377669279429)
  have hsub : S ⊆ Icc (lower row53) (upperPoint row53) := inter_subset_right
  have hm := setIntegral_mono_on ha (hg.mono_set hsub) hs (fun t ht => by
    have hc := actual_kernel_le_proxy row53 basePlane .base row53_cap row53_pos
      ht.2 ht.1.1.1.2.2.1 ht.1.1.1.2.2.2.1
    have hb : proxyKernel basePlane t ≤ 4*boxWeight t*q80 1053377669279429 :=
      mul_le_mul_of_nonneg_left (row53_proxy_numeric t ht.2).2
        (mul_nonneg (by norm_num) (hw t ht.2))
    exact hc.trans hb)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (lower row53) (upperPoint row53))]
      (fun t => 4*boxWeight t*q80 1053377669279429) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (hw t ht)) (by norm_num [q80])
  have hb := hm.trans (setIntegral_mono_set hg hnonneg hsub.eventuallyLE)
  change (∫ t in compactRegion ∩ Icc (lower row53) (upperPoint row53),compactKernel t) ≤
    ∫ t in Icc (lower row53) (upperPoint row53), 4*boxWeight t*q80 1053377669279429 at hb
  rw [← row53_region,integral_mul_const,integral_const_mul,hmass] at hb
  have hm : boxMass (lower row53) (upperPoint row53) =
      logX row53*logY row53*((right row53 : ℝ)-(left row53 : ℝ)) := by
    norm_num [boxMass,lower,upperPoint,logX,logY,zMass,left,right,row53,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  rw [hm] at hb
  have hc : (((right leaf0-left leaf0)*(1053377669279429 : ℚ) : ℚ) : ℝ) ≤
      (38630362268565331 : ℝ) := by
    have h := Int.le_ceil ((right leaf0-left leaf0)*(1053377669279429 : ℚ))
    rw [tailInner_literal] at h
    exact_mod_cast h
  have hi0 : ((right leaf0 : ℝ)-(left leaf0 : ℝ))*q80 1053377669279429 ≤
      q80 38630362268565331 := by
    have h := div_le_div_of_nonneg_right hc
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80)
    push_cast at h
    unfold q80
    calc
      _ = (((right leaf0 : ℝ)-(left leaf0 : ℝ))*1053377669279429)/(2 : ℝ)^80 := by
        ring
      _ ≤ _ := h
  have hgap : 0 ≤ q80 1053377669279429 := by norm_num [q80]
  have hi : ((right row53 : ℝ)-(left row53 : ℝ))*q80 1053377669279429 ≤
      2*q80 38630362268565331 := by
    calc
      _ ≤ (2*((right leaf0 : ℝ)-(left leaf0 : ℝ)))*q80 1053377669279429 :=
        mul_le_mul_of_nonneg_right row53_zWidth_le hgap
      _ = 2*(((right leaf0 : ℝ)-(left leaf0 : ℝ))*q80 1053377669279429) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi0 (by norm_num)
  have hxp : 0 ≤ logX row53 :=
    (Real.log_pos ((one_lt_div (row53_pos 0)).2 (row53_width 0))).le
  have hyp : 0 ≤ logY row53 :=
    (Real.log_pos ((one_lt_div (row53_pos 1)).2 (row53_width 1))).le
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 4*logX row53*logY row53 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hwhole : (∫ t in leafRegion row53,compactKernel t) ≤
      4*logX row53*logY row53*
        (((right row53 : ℝ)-(left row53 : ℝ))*q80 1053377669279429) := by
    nlinarith only [hb]
  have hr := outer_rounding_sound leaf0 true 38630362268565331
    (by intro i; fin_cases i <;> norm_num [lower,leaf0])
    (by intro i; fin_cases i <;> norm_num [lower,upperPoint,leaf0])
    (by norm_num)
  rw [tailLeaf_literal] at hr
  change 2*logX leaf0*logY leaf0*q80 38630362268565331 ≤
    q80 16125661723914382 at hr
  have hlog := mul_le_mul row53_logX_le row53_logY_le hyp
    (hxp.trans row53_logX_le)
  have hinner : 0 ≤ q80 38630362268565331 := by norm_num [q80]
  calc
    (∫ t in leafRegion row53,compactKernel t) ≤
        4*logX row53*logY row53*(2*q80 38630362268565331) :=
      hwhole.trans hscale
    _ = (logX row53*logY row53)*(8*q80 38630362268565331) := by ring
    _ ≤ (logY leaf0*logY leaf0)*(8*q80 38630362268565331) :=
      mul_le_mul_of_nonneg_right hlog (mul_nonneg (by norm_num) hinner)
    _ = 4*(2*logX leaf0*logY leaf0*q80 38630362268565331) := by
      change _ = 4*(2*logY leaf0*logY leaf0*q80 38630362268565331)
      ring
    _ ≤ 4*q80 16125661723914382 :=
      mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = q80 64502646895657528 := by norm_num [q80]

end
end ImbalancedChen.P2OriginalCompactPrimitive2DRow53D10

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow53D10.originalRow53_numeric
