import ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95

/-! Original source row10 only, at fixed DFS position10. Reuse the
accepted actual D95 endpoint, y-log and inner ceiling from row6. The
original compact domain, kernel, basePlane and z cutoff remain unchanged.
This off-diagonal box uses the full coefficient4; no new gap table or
arbitrary-rectangle interface is introduced. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DRow10D95
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DOuter
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DRow6D95
open OriginalThirdBoxMomentsSourceOnly
open OriginalThirdCompactPartitionSourceOnly

/-- Literal original row10, including the unchanged physical z cutoff. -/
def row10 : Rect :=
  ⟨2291/51200,721/12800,849/25600,2291/51200,1/100,2291/51200⟩

theorem row10_region :
    leafRegion row10 = compactRegion ∩ Icc (lower row10) (upperPoint row10) := by
  rw [leaf_eq_slab]
  have hz : zmax row10 = (2291 : ℚ)/51200 := by norm_num [zmax,row10]
  rw [hz]
  rfl

/-- Only the x-log is new; the y-log is the accepted row6 literal. -/
theorem row10LogWidth_values :
    (P2OriginalCompactPrimitive2DLogMoments.logWidth (2291/51200) (721/12800)).lo =
      278282411915919395524616 ∧
    (P2OriginalCompactPrimitive2DLogMoments.logWidth (2291/51200) (721/12800)).hi =
      278282411915919395524683 := by
  decide +kernel

theorem row10Leaf_literal :
    roundedBoxCharge row10 false 57786020156246884 =
      15937485957185360 := by
  simp only [roundedBoxCharge,row10,row10LogWidth_values.2,
    row6LogWidth_values.2,Bool.false_eq_true,if_false]
  decide +kernel

private theorem row10_pos : ∀ i, 0 < lower row10 i := by
  intro i
  fin_cases i <;> norm_num [lower,row10]

private theorem row10_width : ∀ i, lower row10 i < upperPoint row10 i := by
  intro i
  fin_cases i <;> norm_num [lower,upperPoint,row10]

private theorem row10_cap : check row10 basePlane .base = true := by
  decide +kernel

/-- The old argument is at least19/2 on this full proxy box. -/
theorem row10_proxy_numeric (t : BoxPoint)
    (ht : t ∈ Icc (lower row10) (upperPoint row10)) :
    0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 744169601899728 := by
  have hz : (0 : ℝ) < t 2 := (row10_pos 2).trans_le (ht.1 2)
  have hl : (left row10 : ℝ) ≤ (t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2 ≤ (row10.z1 : ℝ) from ht.2 2)
  have hh : (t 2)⁻¹ ≤ (right row10 : ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0 : ℝ) < (row10.z0 : ℝ) from row10_pos 2)
        (show (row10.z0 : ℝ) ≤ t 2 from ht.1 2)
  have ha := proxy_arguments row10 basePlane .base row10_cap
    (by norm_num [row10] : 0 < row10.z0)
    (by norm_num [row10] : row10.z0 ≤ row10.z1)
    (show t 0 ∈ Icc (row10.x0 : ℝ) (row10.x1 : ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1 ∈ Icc (row10.y0 : ℝ) (row10.y1 : ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹ ∈ Icc (left row10 : ℝ) (right row10 : ℝ) from ⟨hl,hh⟩)
  have hA : (0 : ℝ) ≤ (A0 row10 basePlane : ℝ) := by
    norm_num [A0,row10,basePlane]
  have hbase : (19/2 : ℝ) ≤
      (A0 row10 basePlane : ℝ)*(left row10 : ℝ)+(C0 basePlane : ℝ) := by
    norm_num [A0,C0,left,row10,basePlane]
  have hold : (19/2 : ℝ) ≤ proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ :=
    hbase.trans ((add_le_add (mul_le_mul_of_nonneg_left hl hA)
      (le_refl (C0 basePlane : ℝ))).trans ha.1)
  have hs2 : (2 : ℝ) ≤ proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ := by
    linarith only [hold]
  have ht2 := hs2.trans ha.2.1
  have hdiff := thirdTailLowerFactor_difference hs2 ha.2.1
  have hanti := antitoneOn_actualSieveGap
    (show (19/2 : ℝ) ∈ Ici 2 by norm_num)
    (show proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ ∈ Ici 2 from hs2) hold
  have hgap := (div_le_div_of_nonneg_right hanti
    (show (0 : ℝ) ≤ 2*Real.exp Real.eulerMascheroniConstant by positivity)).trans
      actual_d95_le
  have hid : proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ =
      thirdTailLowerFactor (proxyNew (t 0) (t 1) (t 2)⁻¹) -
        thirdTailLowerFactor (proxyOld basePlane (t 0) (t 1) (t 2)⁻¹) := by
    change actualExtendedThirdLowerFactor _ - actualExtendedThirdLowerFactor _ = _
    rw [← OriginalU2CoupledRecurrenceSourceOnly.lower_eq_actual ht2,
      ← OriginalU2CoupledRecurrenceSourceOnly.lower_eq_actual hs2]
    rfl
  rw [hid]
  exact ⟨hdiff.1,hdiff.2.trans hgap⟩

/-- Actual integral of original row10, with nonnegative full-box enlargement
and the accepted inner ceiling used once before outer rounding. -/
theorem originalRow10_numeric :
    (∫ t in leafRegion row10,compactKernel t) ≤ q80 15937485957185360 := by
  have hmass := integral_boxWeight (lower row10) (upperPoint row10) row10_pos
    (fun i => (row10_width i).le)
  have hW : IntegrableOn boxWeight (Icc (lower row10) (upperPoint row10)) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [hmass] at hzero
    exact (ne_of_gt (boxMass_pos _ _ row10_pos row10_width)) hzero
  have hw (t : BoxPoint) (ht : t ∈ Icc (lower row10) (upperPoint row10)) :
      0 ≤ boxWeight t := by
    have hx := (row10_pos 0).trans_le (ht.1 0)
    have hy := (row10_pos 1).trans_le (ht.1 1)
    have hz := (row10_pos 2).trans_le (ht.1 2)
    unfold boxWeight
    positivity
  let S := compactRegion ∩ Icc (lower row10) (upperPoint row10)
  have hs : MeasurableSet S := measurableSet_compactRegion.inter measurableSet_Icc
  have ha : IntegrableOn compactKernel S :=
    integrableOn_compactKernel.mono_set inter_subset_left
  have hg : IntegrableOn (fun t => 4*boxWeight t*q80 744169601899728)
      (Icc (lower row10) (upperPoint row10)) :=
    (hW.const_mul 4).mul_const (q80 744169601899728)
  have hsub : S ⊆ Icc (lower row10) (upperPoint row10) := inter_subset_right
  have hm := setIntegral_mono_on ha (hg.mono_set hsub) hs (fun t ht => by
    have hc := actual_kernel_le_proxy row10 basePlane .base row10_cap row10_pos
      ht.2 ht.1.1.1.2.2.1 ht.1.1.1.2.2.2.1
    have hb : proxyKernel basePlane t ≤ 4*boxWeight t*q80 744169601899728 :=
      mul_le_mul_of_nonneg_left (row10_proxy_numeric t ht.2).2
        (mul_nonneg (by norm_num) (hw t ht.2))
    exact hc.trans hb)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (lower row10) (upperPoint row10))]
      (fun t => 4*boxWeight t*q80 744169601899728) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (hw t ht)) (by norm_num [q80])
  have hb := hm.trans (setIntegral_mono_set hg hnonneg hsub.eventuallyLE)
  change (∫ t in compactRegion ∩ Icc (lower row10) (upperPoint row10),compactKernel t) ≤
    ∫ t in Icc (lower row10) (upperPoint row10), 4*boxWeight t*q80 744169601899728 at hb
  rw [← row10_region,integral_mul_const,integral_const_mul,hmass] at hb
  have hm : boxMass (lower row10) (upperPoint row10) =
      logX row10*logY row10*((right row10 : ℝ)-(left row10 : ℝ)) := by
    norm_num [boxMass,lower,upperPoint,logX,logY,zMass,left,right,row10,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  rw [hm] at hb
  have hc : (((right row10-left row10)*(744169601899728 : ℚ) : ℚ) : ℝ) ≤
      (57786020156246884 : ℝ) := by
    have h := Int.le_ceil ((right row10-left row10)*(744169601899728 : ℚ))
    have he : ⌈(right row10-left row10)*(744169601899728 : ℚ)⌉ =
        (57786020156246884 : ℤ) := by
      simpa only [right,left,row10,row6] using row6Inner_literal
    rw [he] at h
    exact_mod_cast h
  have hi : ((right row10 : ℝ)-(left row10 : ℝ))*q80 744169601899728 ≤
      q80 57786020156246884 := by
    have h := div_le_div_of_nonneg_right hc
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80)
    push_cast at h
    unfold q80
    calc
      _ = (((right row10 : ℝ)-(left row10 : ℝ))*744169601899728)/(2 : ℝ)^80 := by
        ring
      _ ≤ _ := h
  have hxp : 0 ≤ logX row10 :=
    (Real.log_pos ((one_lt_div (row10_pos 0)).2 (row10_width 0))).le
  have hyp : 0 ≤ logY row10 :=
    (Real.log_pos ((one_lt_div (row10_pos 1)).2 (row10_width 1))).le
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 4*logX row10*logY row10 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hwhole : (∫ t in leafRegion row10,compactKernel t) ≤
      4*logX row10*logY row10*
        (((right row10 : ℝ)-(left row10 : ℝ))*q80 744169601899728) := by
    nlinarith only [hb]
  have hr := outer_rounding_sound row10 false 57786020156246884
    row10_pos row10_width (by norm_num)
  rw [row10Leaf_literal] at hr
  exact hwhole.trans (hscale.trans hr)

end
end ImbalancedChen.P2OriginalCompactPrimitive2DRow10D95

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow10D95.originalRow10_numeric
