import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10

/-!
F031 only: original source row14, the sixteenth fixed DFS entry.
The original core/fringe source split is not needed by this whole-box
majorant; the actual compact region, kernel and coefficient FOUR remain.
Both fixed logarithm ratios are at most leaf0's ratio, and the physical
reciprocal z width is at most twice its width. Reuse the accepted D10,
leaf0 inner and outer arithmetic, without new point/log/ceil certificates.
No old leaf actual-integral coverage is used for this new source ID.
-/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DRow14D10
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

/-- Literal original row14, enclosing its unchanged actual compact leaf. -/
def row14 : Rect :=
  ⟨721/12800,407/5120,221/10240,849/25600,1/100,849/25600⟩

theorem row14_region :
    leafRegion row14 = compactRegion ∩ Icc (lower row14) (upperPoint row14) := by
  rw [leaf_eq_slab]
  have hz : zmax row14 = (849 : ℚ)/25600 := by norm_num [zmax,row14]
  rw [hz]
  rfl

private theorem row14_pos : ∀ i, 0 < lower row14 i := by
  intro i
  fin_cases i <;> norm_num [lower,row14]

private theorem row14_width : ∀ i, lower row14 i < upperPoint row14 i := by
  intro i
  fin_cases i <;> norm_num [lower,upperPoint,row14]

private theorem row14_cap : check row14 basePlane .base = true := by
  decide +kernel

/-- Fixed ratio comparison; no logarithm value is newly evaluated. -/
private theorem row14_logX_le : logX row14 ≤ logY leaf0 := by
  exact Real.log_le_log (by norm_num [row14]) (by norm_num [row14,leaf0])

private theorem row14_logY_le : logY row14 ≤ logY leaf0 := by
  exact Real.log_le_log (by norm_num [row14]) (by norm_num [row14,leaf0])

/-- The unchanged full physical z width is bounded by twice the old width. -/
private theorem row14_zWidth_le :
    (right row14 : ℝ)-(left row14 : ℝ) ≤
      2*((right leaf0 : ℝ)-(left leaf0 : ℝ)) := by
  norm_num [right,left,row14,leaf0]

/-- The actual proxy difference uses the already accepted D10 point.
The separate z-width comparison is used only in the integral estimate below. -/
private theorem row14_proxy_numeric (t : BoxPoint)
    (ht : t ∈ Icc (lower row14) (upperPoint row14)) :
    0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 1053377669279429 := by
  have hz : (0 : ℝ) < t 2 := (row14_pos 2).trans_le (ht.1 2)
  have hl : (left row14 : ℝ) ≤ (t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2 ≤ (row14.z1 : ℝ) from ht.2 2)
  have hh : (t 2)⁻¹ ≤ (right row14 : ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0 : ℝ) < (row14.z0 : ℝ) from row14_pos 2)
        (show (row14.z0 : ℝ) ≤ t 2 from ht.1 2)
  have ha := proxy_arguments row14 basePlane .base row14_cap
    (by norm_num [row14] : 0 < row14.z0)
    (by norm_num [row14] : row14.z0 ≤ row14.z1)
    (show t 0 ∈ Icc (row14.x0 : ℝ) (row14.x1 : ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1 ∈ Icc (row14.y0 : ℝ) (row14.y1 : ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹ ∈ Icc (left row14 : ℝ) (right row14 : ℝ) from ⟨hl,hh⟩)
  have hA : (0 : ℝ) ≤ (A0 row14 basePlane : ℝ) := by
    norm_num [A0,row14,basePlane]
  have hbase : (10 : ℝ) ≤
      (A0 row14 basePlane : ℝ)*(left row14 : ℝ)+(C0 basePlane : ℝ) := by
    norm_num [A0,C0,left,row14,basePlane]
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
theorem originalRow14_numeric :
    (∫ t in leafRegion row14,compactKernel t) ≤ q80 64502646895657528 := by
  have hmass := integral_boxWeight (lower row14) (upperPoint row14) row14_pos
    (fun i => (row14_width i).le)
  have hW : IntegrableOn boxWeight (Icc (lower row14) (upperPoint row14)) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [hmass] at hzero
    exact (ne_of_gt (boxMass_pos _ _ row14_pos row14_width)) hzero
  have hw (t : BoxPoint) (ht : t ∈ Icc (lower row14) (upperPoint row14)) :
      0 ≤ boxWeight t := by
    have hx := (row14_pos 0).trans_le (ht.1 0)
    have hy := (row14_pos 1).trans_le (ht.1 1)
    have hz := (row14_pos 2).trans_le (ht.1 2)
    unfold boxWeight
    positivity
  let S := compactRegion ∩ Icc (lower row14) (upperPoint row14)
  have hs : MeasurableSet S := measurableSet_compactRegion.inter measurableSet_Icc
  have ha : IntegrableOn compactKernel S :=
    integrableOn_compactKernel.mono_set inter_subset_left
  have hg : IntegrableOn (fun t => 4*boxWeight t*q80 1053377669279429)
      (Icc (lower row14) (upperPoint row14)) :=
    (hW.const_mul 4).mul_const (q80 1053377669279429)
  have hsub : S ⊆ Icc (lower row14) (upperPoint row14) := inter_subset_right
  have hm := setIntegral_mono_on ha (hg.mono_set hsub) hs (fun t ht => by
    have hc := actual_kernel_le_proxy row14 basePlane .base row14_cap row14_pos
      ht.2 ht.1.1.1.2.2.1 ht.1.1.1.2.2.2.1
    have hb : proxyKernel basePlane t ≤ 4*boxWeight t*q80 1053377669279429 :=
      mul_le_mul_of_nonneg_left (row14_proxy_numeric t ht.2).2
        (mul_nonneg (by norm_num) (hw t ht.2))
    exact hc.trans hb)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (lower row14) (upperPoint row14))]
      (fun t => 4*boxWeight t*q80 1053377669279429) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (hw t ht)) (by norm_num [q80])
  have hb := hm.trans (setIntegral_mono_set hg hnonneg hsub.eventuallyLE)
  change (∫ t in compactRegion ∩ Icc (lower row14) (upperPoint row14),compactKernel t) ≤
    ∫ t in Icc (lower row14) (upperPoint row14), 4*boxWeight t*q80 1053377669279429 at hb
  rw [← row14_region,integral_mul_const,integral_const_mul,hmass] at hb
  have hm : boxMass (lower row14) (upperPoint row14) =
      logX row14*logY row14*((right row14 : ℝ)-(left row14 : ℝ)) := by
    norm_num [boxMass,lower,upperPoint,logX,logY,zMass,left,right,row14,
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
  have hi : ((right row14 : ℝ)-(left row14 : ℝ))*q80 1053377669279429 ≤
      2*q80 38630362268565331 := by
    calc
      _ ≤ (2*((right leaf0 : ℝ)-(left leaf0 : ℝ)))*q80 1053377669279429 :=
        mul_le_mul_of_nonneg_right row14_zWidth_le hgap
      _ = 2*(((right leaf0 : ℝ)-(left leaf0 : ℝ))*q80 1053377669279429) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi0 (by norm_num)
  have hxp : 0 ≤ logX row14 :=
    (Real.log_pos ((one_lt_div (row14_pos 0)).2 (row14_width 0))).le
  have hyp : 0 ≤ logY row14 :=
    (Real.log_pos ((one_lt_div (row14_pos 1)).2 (row14_width 1))).le
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 4*logX row14*logY row14 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hwhole : (∫ t in leafRegion row14,compactKernel t) ≤
      4*logX row14*logY row14*
        (((right row14 : ℝ)-(left row14 : ℝ))*q80 1053377669279429) := by
    nlinarith only [hb]
  have hr := outer_rounding_sound leaf0 true 38630362268565331
    (by intro i; fin_cases i <;> norm_num [lower,leaf0])
    (by intro i; fin_cases i <;> norm_num [lower,upperPoint,leaf0])
    (by norm_num)
  rw [tailLeaf_literal] at hr
  change 2*logX leaf0*logY leaf0*q80 38630362268565331 ≤
    q80 16125661723914382 at hr
  have hlog := mul_le_mul row14_logX_le row14_logY_le hyp
    (hxp.trans row14_logX_le)
  have hinner : 0 ≤ q80 38630362268565331 := by norm_num [q80]
  calc
    (∫ t in leafRegion row14,compactKernel t) ≤
        4*logX row14*logY row14*(2*q80 38630362268565331) :=
      hwhole.trans hscale
    _ = (logX row14*logY row14)*(8*q80 38630362268565331) := by ring
    _ ≤ (logY leaf0*logY leaf0)*(8*q80 38630362268565331) :=
      mul_le_mul_of_nonneg_right hlog (mul_nonneg (by norm_num) hinner)
    _ = 4*(2*logX leaf0*logY leaf0*q80 38630362268565331) := by
      change _ = 4*(2*logY leaf0*logY leaf0*q80 38630362268565331)
      ring
    _ ≤ 4*q80 16125661723914382 :=
      mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = q80 64502646895657528 := by norm_num [q80]

end
end ImbalancedChen.P2OriginalCompactPrimitive2DRow14D10

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow14D10.originalRow14_numeric
