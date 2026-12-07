import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0TailArithmetic
import ImbalancedChen.Part4ActualThirdTailBound

/-! The original leaf0 numeric endpoint, reusing the already proved actual
D10 gap bound. The rectangle, selected plane, diagonal factor and rounding
remain unchanged. No original Q80 node value or primitive prefix is evaluated;
this module does not assert tailPoint_values or tailGap_exact. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10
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

private theorem leaf0_pos : ∀ i, 0 < lower leaf0 i := by
  intro i
  fin_cases i <;> norm_num [lower,leaf0]

private theorem leaf0_width : ∀ i, lower leaf0 i < upperPoint leaf0 i := by
  intro i
  fin_cases i <;> norm_num [lower,upperPoint,leaf0]

private theorem leaf0_cap : check leaf0 basePlane .base = true := by
  decide +kernel

/-- The actual proxy difference is bounded directly by the existing D10
certificate, then by the same literal width used in the accepted arithmetic. -/
theorem leaf0_proxy_numeric (t : BoxPoint)
    (ht : t ∈ Icc (lower leaf0) (upperPoint leaf0)) :
    0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 1053377669279429 := by
  have hz : (0 : ℝ) < t 2 := (leaf0_pos 2).trans_le (ht.1 2)
  have hl : (left leaf0 : ℝ) ≤ (t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2 ≤ (leaf0.z1 : ℝ) from ht.2 2)
  have hh : (t 2)⁻¹ ≤ (right leaf0 : ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0 : ℝ) < (leaf0.z0 : ℝ) from leaf0_pos 2)
        (show (leaf0.z0 : ℝ) ≤ t 2 from ht.1 2)
  have ha := proxy_arguments leaf0 basePlane .base leaf0_cap
    (by norm_num [leaf0] : 0 < leaf0.z0)
    (by norm_num [leaf0] : leaf0.z0 ≤ leaf0.z1)
    (show t 0 ∈ Icc (leaf0.x0 : ℝ) (leaf0.x1 : ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1 ∈ Icc (leaf0.y0 : ℝ) (leaf0.y1 : ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹ ∈ Icc (left leaf0 : ℝ) (right leaf0 : ℝ) from ⟨hl,hh⟩)
  have hA : (0 : ℝ) ≤ (A0 leaf0 basePlane : ℝ) := by
    norm_num [A0,leaf0,basePlane]
  have hbase : (10 : ℝ) ≤
      (A0 leaf0 basePlane : ℝ)*(left leaf0 : ℝ)+(C0 basePlane : ℝ) := by
    norm_num [A0,C0,left,leaf0,basePlane]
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

/-- Same original physical leaf and same previously selected integer endpoint.
Only the actual D10 supplier replaces the missing numerical-table binding. -/
theorem originalLeaf0_numeric :
    (∫ t in leafRegion leaf0,compactKernel t) ≤ q80 16125661723914382 := by
  have hmass := integral_boxWeight (lower leaf0) (upperPoint leaf0) leaf0_pos
    (fun i => (leaf0_width i).le)
  have hW : IntegrableOn boxWeight (Icc (lower leaf0) (upperPoint leaf0)) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [hmass] at hzero
    exact (ne_of_gt (boxMass_pos _ _ leaf0_pos leaf0_width)) hzero
  have hw (t : BoxPoint) (ht : t ∈ Icc (lower leaf0) (upperPoint leaf0)) :
      0 ≤ boxWeight t := by
    have hx := (leaf0_pos 0).trans_le (ht.1 0)
    have hy := (leaf0_pos 1).trans_le (ht.1 1)
    have hz := (leaf0_pos 2).trans_le (ht.1 2)
    unfold boxWeight
    positivity
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (lower leaf0) (upperPoint leaf0))]
      proxyKernel basePlane := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (hw t ht))
      (leaf0_proxy_numeric t ht).1
  have hbound : proxyKernel basePlane ≤ᵐ[volume.restrict
      (Icc (lower leaf0) (upperPoint leaf0))]
      (fun t => 4*boxWeight t*q80 1053377669279429) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_le_mul_of_nonneg_left (leaf0_proxy_numeric t ht).2
      (mul_nonneg (by norm_num) (hw t ht))
  have hb := integral_mono_of_nonneg hnonneg
    ((hW.const_mul 4).mul_const (q80 1053377669279429)) hbound
  rw [integral_mul_const,integral_const_mul,hmass] at hb
  have hm : boxMass (lower leaf0) (upperPoint leaf0) =
      logX leaf0*logY leaf0*((right leaf0 : ℝ)-(left leaf0 : ℝ)) := by
    norm_num [boxMass,lower,upperPoint,logX,logY,zMass,left,right,leaf0,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  rw [hm] at hb
  have hc : (((right leaf0-left leaf0)*(1053377669279429 : ℚ) : ℚ) : ℝ) ≤
      (38630362268565331 : ℝ) := by
    have h := Int.le_ceil ((right leaf0-left leaf0)*(1053377669279429 : ℚ))
    rw [tailInner_literal] at h
    exact_mod_cast h
  have hi : ((right leaf0 : ℝ)-(left leaf0 : ℝ))*q80 1053377669279429 ≤
      q80 38630362268565331 := by
    have h := div_le_div_of_nonneg_right hc
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80)
    push_cast at h
    unfold q80
    calc
      _ = (((right leaf0 : ℝ)-(left leaf0 : ℝ))*1053377669279429)/(2 : ℝ)^80 := by
        ring
      _ ≤ _ := h
  have hxp : 0 ≤ logX leaf0 :=
    (Real.log_pos ((one_lt_div (leaf0_pos 0)).2 (leaf0_width 0))).le
  have hyp : 0 ≤ logY leaf0 :=
    (Real.log_pos ((one_lt_div (leaf0_pos 1)).2 (leaf0_width 1))).le
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 2*logX leaf0*logY leaf0 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hd := diagonal_half_proxy_sound leaf0 basePlane .base leaf0_cap
    leaf0_pos leaf0_width rfl rfl (fun _ => rfl)
  rw [← leaf0_region] at hd
  have hwhole : (∫ t in leafRegion leaf0,compactKernel t) ≤
      2*logX leaf0*logY leaf0*
        (((right leaf0 : ℝ)-(left leaf0 : ℝ))*q80 1053377669279429) := by
    nlinarith only [hd,hb]
  have hr := outer_rounding_sound leaf0 true 38630362268565331
    leaf0_pos leaf0_width (by norm_num)
  rw [tailLeaf_literal] at hr
  exact hwhole.trans (hscale.trans hr)

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric
