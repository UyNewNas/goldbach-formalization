import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10

/-! SOURCE CANDIDATE / UNCOMPILED. Exact original subtree ref4,
rows 0..5, bounded by the already accepted actual D10 certificate.
The compact domain, actual kernel and original basePlane are unchanged.
Only this six-leaf prefix is selected; no point table or primitive prefix
is rebuilt. The five tail leaves have no new acceptance until this module
and the concrete fixedRows consumer pass strict/kernel/DAG checks. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10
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

/-- The original subtree ref4 is the first six DFS leaves. Its old
literal outer boundary is 26707230720 / 805306368000 = 849/25600. -/
def prefix6 : Rect :=
  ⟨1/100,849/25600,1/100,849/25600,1/100,849/25600⟩

theorem prefix6_region :
    leafRegion prefix6 = compactRegion ∩ Icc (lower prefix6) (upperPoint prefix6) := by
  rw [leaf_eq_slab]
  have hz : zmax prefix6 = (849 : ℚ)/25600 := by norm_num [zmax,prefix6]
  rw [hz]
  rfl

theorem prefix6LogWidth_values :
    (P2OriginalCompactPrimitive2DLogMoments.logWidth (1/100) (849/25600)).lo =
      1449359092365004744331442 ∧
    (P2OriginalCompactPrimitive2DLogMoments.logWidth (1/100) (849/25600)).hi =
      1449359092365004744331574 := by
  decide +kernel

theorem prefix6Inner_literal :
    ⌈(right prefix6-left prefix6)*(1053377669279429 : ℚ)⌉ =
      (73575142271225136 : ℤ) := by
  decide +kernel

theorem prefix6Leaf_literal :
    roundedBoxCharge prefix6 true 73575142271225136 =
      211501668934407565 := by
  simp only [roundedBoxCharge,prefix6,prefix6LogWidth_values.2,if_true]
  decide +kernel

private theorem prefix6_pos : ∀ i, 0 < lower prefix6 i := by
  intro i
  fin_cases i <;> norm_num [lower,prefix6]

private theorem prefix6_width : ∀ i, lower prefix6 i < upperPoint prefix6 i := by
  intro i
  fin_cases i <;> norm_num [lower,upperPoint,prefix6]

private theorem prefix6_cap : check prefix6 basePlane .base = true := by
  decide +kernel

/-- The actual proxy difference is bounded directly by the existing D10
certificate, then by the same literal width used in the accepted arithmetic. -/
theorem prefix6_proxy_numeric (t : BoxPoint)
    (ht : t ∈ Icc (lower prefix6) (upperPoint prefix6)) :
    0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 1053377669279429 := by
  have hz : (0 : ℝ) < t 2 := (prefix6_pos 2).trans_le (ht.1 2)
  have hl : (left prefix6 : ℝ) ≤ (t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2 ≤ (prefix6.z1 : ℝ) from ht.2 2)
  have hh : (t 2)⁻¹ ≤ (right prefix6 : ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0 : ℝ) < (prefix6.z0 : ℝ) from prefix6_pos 2)
        (show (prefix6.z0 : ℝ) ≤ t 2 from ht.1 2)
  have ha := proxy_arguments prefix6 basePlane .base prefix6_cap
    (by norm_num [prefix6] : 0 < prefix6.z0)
    (by norm_num [prefix6] : prefix6.z0 ≤ prefix6.z1)
    (show t 0 ∈ Icc (prefix6.x0 : ℝ) (prefix6.x1 : ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1 ∈ Icc (prefix6.y0 : ℝ) (prefix6.y1 : ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹ ∈ Icc (left prefix6 : ℝ) (right prefix6 : ℝ) from ⟨hl,hh⟩)
  have hA : (0 : ℝ) ≤ (A0 prefix6 basePlane : ℝ) := by
    norm_num [A0,prefix6,basePlane]
  have hbase : (10 : ℝ) ≤
      (A0 prefix6 basePlane : ℝ)*(left prefix6 : ℝ)+(C0 basePlane : ℝ) := by
    norm_num [A0,C0,left,prefix6,basePlane]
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

/-- Actual integral of the first six original DFS leaves, grouped by their
existing common square boundary. The displayed numeric endpoint is a new
candidate until strict compilation, independent kernel and DAG checks pass. -/
theorem originalPrefix6_numeric :
    (∫ t in leafRegion prefix6,compactKernel t) ≤ q80 211501668934407565 := by
  have hmass := integral_boxWeight (lower prefix6) (upperPoint prefix6) prefix6_pos
    (fun i => (prefix6_width i).le)
  have hW : IntegrableOn boxWeight (Icc (lower prefix6) (upperPoint prefix6)) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [hmass] at hzero
    exact (ne_of_gt (boxMass_pos _ _ prefix6_pos prefix6_width)) hzero
  have hw (t : BoxPoint) (ht : t ∈ Icc (lower prefix6) (upperPoint prefix6)) :
      0 ≤ boxWeight t := by
    have hx := (prefix6_pos 0).trans_le (ht.1 0)
    have hy := (prefix6_pos 1).trans_le (ht.1 1)
    have hz := (prefix6_pos 2).trans_le (ht.1 2)
    unfold boxWeight
    positivity
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (lower prefix6) (upperPoint prefix6))]
      proxyKernel basePlane := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (hw t ht))
      (prefix6_proxy_numeric t ht).1
  have hbound : proxyKernel basePlane ≤ᵐ[volume.restrict
      (Icc (lower prefix6) (upperPoint prefix6))]
      (fun t => 4*boxWeight t*q80 1053377669279429) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_le_mul_of_nonneg_left (prefix6_proxy_numeric t ht).2
      (mul_nonneg (by norm_num) (hw t ht))
  have hb := integral_mono_of_nonneg hnonneg
    ((hW.const_mul 4).mul_const (q80 1053377669279429)) hbound
  rw [integral_mul_const,integral_const_mul,hmass] at hb
  have hm : boxMass (lower prefix6) (upperPoint prefix6) =
      logX prefix6*logY prefix6*((right prefix6 : ℝ)-(left prefix6 : ℝ)) := by
    norm_num [boxMass,lower,upperPoint,logX,logY,zMass,left,right,prefix6,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  rw [hm] at hb
  have hc : (((right prefix6-left prefix6)*(1053377669279429 : ℚ) : ℚ) : ℝ) ≤
      (73575142271225136 : ℝ) := by
    have h := Int.le_ceil ((right prefix6-left prefix6)*(1053377669279429 : ℚ))
    rw [prefix6Inner_literal] at h
    exact_mod_cast h
  have hi : ((right prefix6 : ℝ)-(left prefix6 : ℝ))*q80 1053377669279429 ≤
      q80 73575142271225136 := by
    have h := div_le_div_of_nonneg_right hc
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80)
    push_cast at h
    unfold q80
    calc
      _ = (((right prefix6 : ℝ)-(left prefix6 : ℝ))*1053377669279429)/(2 : ℝ)^80 := by
        ring
      _ ≤ _ := h
  have hxp : 0 ≤ logX prefix6 :=
    (Real.log_pos ((one_lt_div (prefix6_pos 0)).2 (prefix6_width 0))).le
  have hyp : 0 ≤ logY prefix6 :=
    (Real.log_pos ((one_lt_div (prefix6_pos 1)).2 (prefix6_width 1))).le
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 2*logX prefix6*logY prefix6 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hd := diagonal_half_proxy_sound prefix6 basePlane .base prefix6_cap
    prefix6_pos prefix6_width rfl rfl (fun _ => rfl)
  rw [← prefix6_region] at hd
  have hwhole : (∫ t in leafRegion prefix6,compactKernel t) ≤
      2*logX prefix6*logY prefix6*
        (((right prefix6 : ℝ)-(left prefix6 : ℝ))*q80 1053377669279429) := by
    nlinarith only [hd,hb]
  have hr := outer_rounding_sound prefix6 true 73575142271225136
    prefix6_pos prefix6_width (by norm_num)
  rw [prefix6Leaf_literal] at hr
  exact hwhole.trans (hscale.trans hr)

end
end ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10.originalPrefix6_numeric
