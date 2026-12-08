import ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10
import Batteries.Tactic.OpenPrivate

/-! Original source row6 only, the tenth fixed DFS term. Reuse the
already compiled D10 dyadic cell theorem at its old endpoint 19/2; its
original row18 polynomial and error are unchanged. The old compact domain,
kernel, basePlane and cutoff remain fixed. This diagonal box uses the
accepted x/y half-box theorem, and all remaining DFS integrals stay unpaid. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95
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

/-- Local names for two already compiled private suppliers; no new aliases
or replacement proofs are exported. -/
open private all_cells eval_one from ImbalancedChen.Part4ActualThirdTailBound

/-- Finite endpoint of the already accepted original cell18 polynomial. -/
theorem d95_endpoint : D10DyadicListCertificate.endValue 18 = 7060815346243408 := by
  decide +kernel

theorem d95_error : D10DyadicListCertificate.err 18 = 8795871803999 := by
  decide +kernel

private theorem d95_scaled_le :
    D10DyadicListCertificate.scaledSource (19/2) ≤ (7069611218047407 : ℝ) := by
  have h :=
    all_cells
      18 (by norm_num) (by norm_num) (19/2) (by
        change (18 : ℝ)/2 ≤ 19/2 ∧ 19/2 ≤ (18 : ℝ)/2+1/2
        norm_num)
  change |D10DyadicListCertificate.scaledSource (19/2) -
    D10DyadicListCertificate.evalList (D10DyadicListCertificate.row 18)
      (2*((19/2 : ℝ)-(18 : ℝ)/2))| ≤ (D10DyadicListCertificate.err 18 : ℝ) at h
  have hp : D10DyadicListCertificate.evalList (D10DyadicListCertificate.row 18) 1 =
      (7060815346243408 : ℝ) := by
    rw [eval_one]
    change (D10DyadicListCertificate.endValue 18 : ℝ) = _
    rw [d95_endpoint]
    norm_num
  rw [show 2*((19/2 : ℝ)-(18 : ℝ)/2)=1 by norm_num, hp, d95_error] at h
  norm_num only [Int.cast_ofNat] at h
  linarith only [(abs_le.mp h).2]

/-- The same actual normalized gap as D10, evaluated at the previously
proved cell18 right endpoint. No new delayed-function table is built. -/
theorem actual_d95_le :
    actualSieveGap (19/2 : ℝ) / (2*Real.exp Real.eulerMascheroniConstant) ≤
      q80 744169601899728 := by
  have hs := d95_scaled_le
  have hscale : (0 : ℝ) < (D10DyadicListCertificate.scale : ℝ) := by
    norm_num [D10DyadicListCertificate.scale]
  have heq : actualSieveGap (19/2 : ℝ) /
      (2*Real.exp Real.eulerMascheroniConstant) =
        D10DyadicListCertificate.scaledSource (19/2) /
          ((19/2 : ℝ)*(D10DyadicListCertificate.scale : ℝ)) := by
    rw [actualSieveGap_eq_source (by norm_num : (2 : ℝ) ≤ 19/2)]
    dsimp [D10DyadicListCertificate.scaledSource]
    field_simp [hscale.ne', ne_of_gt (Real.exp_pos Real.eulerMascheroniConstant)]
  rw [heq]
  calc
    _ ≤ 7069611218047407 / ((19/2 : ℝ)*(D10DyadicListCertificate.scale : ℝ)) :=
      div_le_div_of_nonneg_right hs (by positivity)
    _ ≤ q80 744169601899728 := by norm_num [D10DyadicListCertificate.scale,q80]

/-- The literal original source row6, at zero-based DFS position9. -/
def row6 : Rect :=
  ⟨849/25600,2291/51200,849/25600,2291/51200,1/100,2291/51200⟩

theorem row6_region :
    leafRegion row6 = compactRegion ∩ Icc (lower row6) (upperPoint row6) := by
  rw [leaf_eq_slab]
  have hz : zmax row6 = (2291 : ℚ)/51200 := by norm_num [zmax,row6]
  rw [hz]
  rfl

theorem row6LogWidth_values :
    (P2OriginalCompactPrimitive2DLogMoments.logWidth (849/25600) (2291/51200)).lo =
      362118394745380470817336 ∧
    (P2OriginalCompactPrimitive2DLogMoments.logWidth (849/25600) (2291/51200)).hi =
      362118394745380470817403 := by
  decide +kernel

theorem row6Inner_literal :
    ⌈(right row6-left row6)*(744169601899728 : ℚ)⌉ =
      (57786020156246884 : ℤ) := by
  decide +kernel

theorem row6Leaf_literal :
    roundedBoxCharge row6 true 57786020156246884 =
      10369424340113778 := by
  simp only [roundedBoxCharge,row6,row6LogWidth_values.2,if_true]
  decide +kernel

private theorem row6_pos : ∀ i, 0 < lower row6 i := by
  intro i
  fin_cases i <;> norm_num [lower,row6]

private theorem row6_width : ∀ i, lower row6 i < upperPoint row6 i := by
  intro i
  fin_cases i <;> norm_num [lower,upperPoint,row6]

private theorem row6_cap : check row6 basePlane .base = true := by
  decide +kernel

/-- The actual proxy difference is bounded by the original dyadic
cell18 endpoint, then by the same Q80 scale used by the old checker. -/
theorem row6_proxy_numeric (t : BoxPoint)
    (ht : t ∈ Icc (lower row6) (upperPoint row6)) :
    0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 744169601899728 := by
  have hz : (0 : ℝ) < t 2 := (row6_pos 2).trans_le (ht.1 2)
  have hl : (left row6 : ℝ) ≤ (t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2 ≤ (row6.z1 : ℝ) from ht.2 2)
  have hh : (t 2)⁻¹ ≤ (right row6 : ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0 : ℝ) < (row6.z0 : ℝ) from row6_pos 2)
        (show (row6.z0 : ℝ) ≤ t 2 from ht.1 2)
  have ha := proxy_arguments row6 basePlane .base row6_cap
    (by norm_num [row6] : 0 < row6.z0)
    (by norm_num [row6] : row6.z0 ≤ row6.z1)
    (show t 0 ∈ Icc (row6.x0 : ℝ) (row6.x1 : ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1 ∈ Icc (row6.y0 : ℝ) (row6.y1 : ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹ ∈ Icc (left row6 : ℝ) (right row6 : ℝ) from ⟨hl,hh⟩)
  have hA : (0 : ℝ) ≤ (A0 row6 basePlane : ℝ) := by
    norm_num [A0,row6,basePlane]
  have hbase : (19/2 : ℝ) ≤
      (A0 row6 basePlane : ℝ)*(left row6 : ℝ)+(C0 basePlane : ℝ) := by
    norm_num [A0,C0,left,row6,basePlane]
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

/-- Actual compact-kernel integral on the unchanged original source row6.
The endpoint consumes the old dyadic supplier and the exact box arithmetic. -/
theorem originalRow6_numeric :
    (∫ t in leafRegion row6,compactKernel t) ≤ q80 10369424340113778 := by
  have hmass := integral_boxWeight (lower row6) (upperPoint row6) row6_pos
    (fun i => (row6_width i).le)
  have hW : IntegrableOn boxWeight (Icc (lower row6) (upperPoint row6)) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [hmass] at hzero
    exact (ne_of_gt (boxMass_pos _ _ row6_pos row6_width)) hzero
  have hw (t : BoxPoint) (ht : t ∈ Icc (lower row6) (upperPoint row6)) :
      0 ≤ boxWeight t := by
    have hx := (row6_pos 0).trans_le (ht.1 0)
    have hy := (row6_pos 1).trans_le (ht.1 1)
    have hz := (row6_pos 2).trans_le (ht.1 2)
    unfold boxWeight
    positivity
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (lower row6) (upperPoint row6))]
      proxyKernel basePlane := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (hw t ht))
      (row6_proxy_numeric t ht).1
  have hbound : proxyKernel basePlane ≤ᵐ[volume.restrict
      (Icc (lower row6) (upperPoint row6))]
      (fun t => 4*boxWeight t*q80 744169601899728) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_le_mul_of_nonneg_left (row6_proxy_numeric t ht).2
      (mul_nonneg (by norm_num) (hw t ht))
  have hb := integral_mono_of_nonneg hnonneg
    ((hW.const_mul 4).mul_const (q80 744169601899728)) hbound
  rw [integral_mul_const,integral_const_mul,hmass] at hb
  have hm : boxMass (lower row6) (upperPoint row6) =
      logX row6*logY row6*((right row6 : ℝ)-(left row6 : ℝ)) := by
    norm_num [boxMass,lower,upperPoint,logX,logY,zMass,left,right,row6,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  rw [hm] at hb
  have hc : (((right row6-left row6)*(744169601899728 : ℚ) : ℚ) : ℝ) ≤
      (57786020156246884 : ℝ) := by
    have h := Int.le_ceil ((right row6-left row6)*(744169601899728 : ℚ))
    rw [row6Inner_literal] at h
    exact_mod_cast h
  have hi : ((right row6 : ℝ)-(left row6 : ℝ))*q80 744169601899728 ≤
      q80 57786020156246884 := by
    have h := div_le_div_of_nonneg_right hc
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80)
    push_cast at h
    unfold q80
    calc
      _ = (((right row6 : ℝ)-(left row6 : ℝ))*744169601899728)/(2 : ℝ)^80 := by
        ring
      _ ≤ _ := h
  have hxp : 0 ≤ logX row6 :=
    (Real.log_pos ((one_lt_div (row6_pos 0)).2 (row6_width 0))).le
  have hyp : 0 ≤ logY row6 :=
    (Real.log_pos ((one_lt_div (row6_pos 1)).2 (row6_width 1))).le
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 2*logX row6*logY row6 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hd := diagonal_half_proxy_sound row6 basePlane .base row6_cap
    row6_pos row6_width rfl rfl (fun _ => rfl)
  rw [← row6_region] at hd
  have hwhole : (∫ t in leafRegion row6,compactKernel t) ≤
      2*logX row6*logY row6*
        (((right row6 : ℝ)-(left row6 : ℝ))*q80 744169601899728) := by
    nlinarith only [hd,hb]
  have hr := outer_rounding_sound row6 true 57786020156246884
    row6_pos row6_width (by norm_num)
  rw [row6Leaf_literal] at hr
  exact hwhole.trans (hscale.trans hr)

end
end ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95.actual_d95_le
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95.originalRow6_numeric
