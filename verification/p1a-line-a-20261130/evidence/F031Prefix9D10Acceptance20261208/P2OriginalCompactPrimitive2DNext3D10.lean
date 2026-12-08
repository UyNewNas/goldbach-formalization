import ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10

/-! Exact original subtree ref6: the next three fixed DFS leaves, original
source rows 7, 8, 9. Reuse the accepted actual D10 certificate and the
prefix6 y-log and reciprocal-width arithmetic. The original compact domain,
kernel and basePlane are unchanged. This is an off-diagonal box, with the
full coefficient 4; no diagonal half factor is used. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DNext3D10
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
open P2OriginalCompactPrimitive2DPrefix6D10
open OriginalThirdBoxMomentsSourceOnly
open OriginalThirdCompactPartitionSourceOnly

/-- Original ref6 bounds, after applying the unchanged z cutoff. -/
def next3 : Rect :=
  ⟨849/25600,721/12800,1/100,849/25600,1/100,849/25600⟩

theorem next3_region :
    leafRegion next3 = compactRegion ∩ Icc (lower next3) (upperPoint next3) := by
  rw [leaf_eq_slab]
  have hz : zmax next3 = (849 : ℚ)/25600 := by norm_num [zmax,next3]
  rw [hz]
  rfl

theorem next3LogWidth_values :
    (P2OriginalCompactPrimitive2DLogMoments.logWidth (849/25600) (721/12800)).lo =
      640400806661299866341960 ∧
    (P2OriginalCompactPrimitive2DLogMoments.logWidth (849/25600) (721/12800)).hi =
      640400806661299866342027 := by
  decide +kernel

theorem next3Leaf_literal :
    roundedBoxCharge next3 false 73575142271225136 =
      186904460198046329 := by
  simp only [roundedBoxCharge,next3,next3LogWidth_values.2,
    prefix6LogWidth_values.2,Bool.false_eq_true,if_false]
  decide +kernel

private theorem next3_pos : ∀ i, 0 < lower next3 i := by
  intro i
  fin_cases i <;> norm_num [lower,next3]

private theorem next3_width : ∀ i, lower next3 i < upperPoint next3 i := by
  intro i
  fin_cases i <;> norm_num [lower,upperPoint,next3]

private theorem next3_cap : check next3 basePlane .base = true := by
  decide +kernel

/-- The actual proxy difference is bounded directly by the existing D10
certificate, then by the same literal width used in the accepted arithmetic. -/
theorem next3_proxy_numeric (t : BoxPoint)
    (ht : t ∈ Icc (lower next3) (upperPoint next3)) :
    0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 1053377669279429 := by
  have hz : (0 : ℝ) < t 2 := (next3_pos 2).trans_le (ht.1 2)
  have hl : (left next3 : ℝ) ≤ (t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2 ≤ (next3.z1 : ℝ) from ht.2 2)
  have hh : (t 2)⁻¹ ≤ (right next3 : ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0 : ℝ) < (next3.z0 : ℝ) from next3_pos 2)
        (show (next3.z0 : ℝ) ≤ t 2 from ht.1 2)
  have ha := proxy_arguments next3 basePlane .base next3_cap
    (by norm_num [next3] : 0 < next3.z0)
    (by norm_num [next3] : next3.z0 ≤ next3.z1)
    (show t 0 ∈ Icc (next3.x0 : ℝ) (next3.x1 : ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1 ∈ Icc (next3.y0 : ℝ) (next3.y1 : ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹ ∈ Icc (left next3 : ℝ) (right next3 : ℝ) from ⟨hl,hh⟩)
  have hA : (0 : ℝ) ≤ (A0 next3 basePlane : ℝ) := by
    norm_num [A0,next3,basePlane]
  have hbase : (10 : ℝ) ≤
      (A0 next3 basePlane : ℝ)*(left next3 : ℝ)+(C0 basePlane : ℝ) := by
    norm_num [A0,C0,left,next3,basePlane]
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

/-- Actual compact-kernel contribution of the original next three DFS
leaves. The bounding integral uses the full positive box mass, retaining
all of the original compact-domain restrictions in the left-hand side. -/
theorem originalNext3_numeric :
    (∫ t in leafRegion next3,compactKernel t) ≤ q80 186904460198046329 := by
  have hmass := integral_boxWeight (lower next3) (upperPoint next3) next3_pos
    (fun i => (next3_width i).le)
  have hW : IntegrableOn boxWeight (Icc (lower next3) (upperPoint next3)) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [hmass] at hzero
    exact (ne_of_gt (boxMass_pos _ _ next3_pos next3_width)) hzero
  have hw (t : BoxPoint) (ht : t ∈ Icc (lower next3) (upperPoint next3)) :
      0 ≤ boxWeight t := by
    have hx := (next3_pos 0).trans_le (ht.1 0)
    have hy := (next3_pos 1).trans_le (ht.1 1)
    have hz := (next3_pos 2).trans_le (ht.1 2)
    unfold boxWeight
    positivity
  let S := compactRegion ∩ Icc (lower next3) (upperPoint next3)
  have hs : MeasurableSet S := measurableSet_compactRegion.inter measurableSet_Icc
  have ha : IntegrableOn compactKernel S :=
    integrableOn_compactKernel.mono_set inter_subset_left
  have hg : IntegrableOn (fun t => 4*boxWeight t*q80 1053377669279429)
      (Icc (lower next3) (upperPoint next3)) :=
    (hW.const_mul 4).mul_const (q80 1053377669279429)
  have hsub : S ⊆ Icc (lower next3) (upperPoint next3) := inter_subset_right
  have hm := setIntegral_mono_on ha (hg.mono_set hsub) hs (fun t ht => by
    have hc := actual_kernel_le_proxy next3 basePlane .base next3_cap next3_pos
      ht.2 ht.1.1.1.2.2.1 ht.1.1.1.2.2.2.1
    have hb : proxyKernel basePlane t ≤ 4*boxWeight t*q80 1053377669279429 :=
      mul_le_mul_of_nonneg_left (next3_proxy_numeric t ht.2).2
        (mul_nonneg (by norm_num) (hw t ht.2))
    exact hc.trans hb)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (lower next3) (upperPoint next3))]
      (fun t => 4*boxWeight t*q80 1053377669279429) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (hw t ht)) (by norm_num [q80])
  have hb := hm.trans (setIntegral_mono_set hg hnonneg hsub.eventuallyLE)
  change (∫ t in compactRegion ∩ Icc (lower next3) (upperPoint next3),compactKernel t) ≤
    ∫ t in Icc (lower next3) (upperPoint next3), 4*boxWeight t*q80 1053377669279429 at hb
  rw [← next3_region,integral_mul_const,integral_const_mul,hmass] at hb
  have hm : boxMass (lower next3) (upperPoint next3) =
      logX next3*logY next3*((right next3 : ℝ)-(left next3 : ℝ)) := by
    norm_num [boxMass,lower,upperPoint,logX,logY,zMass,left,right,next3,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  rw [hm] at hb
  have hc : (((right next3-left next3)*(1053377669279429 : ℚ) : ℚ) : ℝ) ≤
      (73575142271225136 : ℝ) := by
    have h := Int.le_ceil ((right next3-left next3)*(1053377669279429 : ℚ))
    have he : ⌈(right next3-left next3)*(1053377669279429 : ℚ)⌉ =
        (73575142271225136 : ℤ) := by
      simpa only [right,left,next3,prefix6] using prefix6Inner_literal
    rw [he] at h
    exact_mod_cast h
  have hi : ((right next3 : ℝ)-(left next3 : ℝ))*q80 1053377669279429 ≤
      q80 73575142271225136 := by
    have h := div_le_div_of_nonneg_right hc
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80)
    push_cast at h
    unfold q80
    calc
      _ = (((right next3 : ℝ)-(left next3 : ℝ))*1053377669279429)/(2 : ℝ)^80 := by
        ring
      _ ≤ _ := h
  have hxp : 0 ≤ logX next3 :=
    (Real.log_pos ((one_lt_div (next3_pos 0)).2 (next3_width 0))).le
  have hyp : 0 ≤ logY next3 :=
    (Real.log_pos ((one_lt_div (next3_pos 1)).2 (next3_width 1))).le
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 4*logX next3*logY next3 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hwhole : (∫ t in leafRegion next3,compactKernel t) ≤
      4*logX next3*logY next3*
        (((right next3 : ℝ)-(left next3 : ℝ))*q80 1053377669279429) := by
    nlinarith only [hb]
  have hr := outer_rounding_sound next3 false 73575142271225136
    next3_pos next3_width (by norm_num)
  rw [next3Leaf_literal] at hr
  exact hwhole.trans (hscale.trans hr)

end
end ImbalancedChen.P2OriginalCompactPrimitive2DNext3D10

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DNext3D10.originalNext3_numeric
