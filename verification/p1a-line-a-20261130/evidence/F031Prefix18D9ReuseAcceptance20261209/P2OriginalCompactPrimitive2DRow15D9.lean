import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0D10
import ImbalancedChen.P2OriginalCompactPrimitive2DRow11D7D9

/-!
F031 only: original source row15, the eighteenth fixed DFS entry.
Its whole-box old-parameter lower bound is at least9 but below10.
Reuse the accepted actual D9 point. Both logarithm ratios are bounded
by leaf0's ratio; a fixed rational comparison bounds this row's full
reciprocal-z-width times D9 by9 times the old outer-rounding input.
The actual compact region, kernel and coefficient FOUR remain.
No new point/log/ceil certificates or geometric split are introduced.
No old leaf actual-integral coverage supplies this new source ID.
-/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DRow15D9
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

/-- Literal original row15, enclosing its unchanged actual compact leaf. -/
def row15 : Rect :=
  ⟨721/12800,407/5120,849/25600,2291/51200,1/100,2291/51200⟩

theorem row15_region :
    leafRegion row15 = compactRegion ∩ Icc (lower row15) (upperPoint row15) := by
  rw [leaf_eq_slab]
  have hz : zmax row15 = (2291 : ℚ)/51200 := by norm_num [zmax,row15]
  rw [hz]
  rfl

private theorem row15_pos : ∀ i, 0 < lower row15 i := by
  intro i
  fin_cases i <;> norm_num [lower,row15]

private theorem row15_width : ∀ i, lower row15 i < upperPoint row15 i := by
  intro i
  fin_cases i <;> norm_num [lower,upperPoint,row15]

private theorem row15_cap : check row15 basePlane .base = true := by
  decide +kernel

/-- Fixed ratio comparison; no logarithm value is newly evaluated. -/
private theorem row15_logX_le : logX row15 ≤ logY leaf0 := by
  exact Real.log_le_log (by norm_num [row15]) (by norm_num [row15,leaf0])

private theorem row15_logY_le : logY row15 ≤ logY leaf0 := by
  exact Real.log_le_log (by norm_num [row15]) (by norm_num [row15,leaf0])

/-- Fixed weighted-width comparison to the already accepted outer input.
This is a rational inequality, not a new inner-ceiling certificate. -/
private theorem row15_inner_le :
    ((right row15 : ℝ)-(left row15 : ℝ))*q80 4341968680965807 ≤
      9*q80 38630362268565331 := by
  norm_num [right,left,row15,q80]

/-- The actual proxy difference uses the existing D9 point. -/
private theorem row15_proxy_numeric (t : BoxPoint)
    (ht : t ∈ Icc (lower row15) (upperPoint row15)) :
    0 ≤ proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ≤ q80 4341968680965807 := by
  have hz : (0 : ℝ) < t 2 := (row15_pos 2).trans_le (ht.1 2)
  have hl : (left row15 : ℝ) ≤ (t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2 ≤ (row15.z1 : ℝ) from ht.2 2)
  have hh : (t 2)⁻¹ ≤ (right row15 : ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0 : ℝ) < (row15.z0 : ℝ) from row15_pos 2)
        (show (row15.z0 : ℝ) ≤ t 2 from ht.1 2)
  have ha := proxy_arguments row15 basePlane .base row15_cap
    (by norm_num [row15] : 0 < row15.z0)
    (by norm_num [row15] : row15.z0 ≤ row15.z1)
    (show t 0 ∈ Icc (row15.x0 : ℝ) (row15.x1 : ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1 ∈ Icc (row15.y0 : ℝ) (row15.y1 : ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹ ∈ Icc (left row15 : ℝ) (right row15 : ℝ) from ⟨hl,hh⟩)
  have hA : (0 : ℝ) ≤ (A0 row15 basePlane : ℝ) := by
    norm_num [A0,row15,basePlane]
  have hbase : (9 : ℝ) ≤
      (A0 row15 basePlane : ℝ)*(left row15 : ℝ)+(C0 basePlane : ℝ) := by
    norm_num [A0,C0,left,row15,basePlane]
  have hold : (9 : ℝ) ≤ proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ :=
    hbase.trans ((add_le_add (mul_le_mul_of_nonneg_left hl hA)
      (le_refl (C0 basePlane : ℝ))).trans ha.1)
  have hs2 : (2 : ℝ) ≤ proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ := by
    linarith only [hold]
  have ht2 := hs2.trans ha.2.1
  have hdiff := thirdTailLowerFactor_difference hs2 ha.2.1
  have hanti := antitoneOn_actualSieveGap
    (show (9 : ℝ) ∈ Ici 2 by norm_num)
    (show proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ ∈ Ici 2 from hs2) hold
  have hgap := (div_le_div_of_nonneg_right hanti
    (show (0 : ℝ) ≤ 2*Real.exp Real.eulerMascheroniConstant by positivity)).trans
      P2OriginalCompactPrimitive2DRow11D7D9.actual_d9_le
  have hid : proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ =
      thirdTailLowerFactor (proxyNew (t 0) (t 1) (t 2)⁻¹) -
        thirdTailLowerFactor (proxyOld basePlane (t 0) (t 1) (t 2)⁻¹) := by
    change actualExtendedThirdLowerFactor _ - actualExtendedThirdLowerFactor _ = _
    rw [← OriginalU2CoupledRecurrenceSourceOnly.lower_eq_actual ht2,
      ← OriginalU2CoupledRecurrenceSourceOnly.lower_eq_actual hs2]
    rfl
  rw [hid]
  exact ⟨hdiff.1,hdiff.2.trans hgap⟩

/-- The same actual compact-kernel contribution, bounded through the
full nonnegative box majorant with coefficient4. The old leaf0 theorem
is consumed only at its analytic outer-rounding statement, not as an
inclusion or comparison between the two actual leaf regions. -/
theorem originalRow15_numeric :
    (∫ t in leafRegion row15,compactKernel t) ≤ q80 290261911030458876 := by
  have hmass := integral_boxWeight (lower row15) (upperPoint row15) row15_pos
    (fun i => (row15_width i).le)
  have hW : IntegrableOn boxWeight (Icc (lower row15) (upperPoint row15)) := by
    by_contra hn
    have hzero := integral_undef hn
    rw [hmass] at hzero
    exact (ne_of_gt (boxMass_pos _ _ row15_pos row15_width)) hzero
  have hw (t : BoxPoint) (ht : t ∈ Icc (lower row15) (upperPoint row15)) :
      0 ≤ boxWeight t := by
    have hx := (row15_pos 0).trans_le (ht.1 0)
    have hy := (row15_pos 1).trans_le (ht.1 1)
    have hz := (row15_pos 2).trans_le (ht.1 2)
    unfold boxWeight
    positivity
  let S := compactRegion ∩ Icc (lower row15) (upperPoint row15)
  have hs : MeasurableSet S := measurableSet_compactRegion.inter measurableSet_Icc
  have ha : IntegrableOn compactKernel S :=
    integrableOn_compactKernel.mono_set inter_subset_left
  have hg : IntegrableOn (fun t => 4*boxWeight t*q80 4341968680965807)
      (Icc (lower row15) (upperPoint row15)) :=
    (hW.const_mul 4).mul_const (q80 4341968680965807)
  have hsub : S ⊆ Icc (lower row15) (upperPoint row15) := inter_subset_right
  have hm := setIntegral_mono_on ha (hg.mono_set hsub) hs (fun t ht => by
    have hc := actual_kernel_le_proxy row15 basePlane .base row15_cap row15_pos
      ht.2 ht.1.1.1.2.2.1 ht.1.1.1.2.2.2.1
    have hb : proxyKernel basePlane t ≤ 4*boxWeight t*q80 4341968680965807 :=
      mul_le_mul_of_nonneg_left (row15_proxy_numeric t ht.2).2
        (mul_nonneg (by norm_num) (hw t ht.2))
    exact hc.trans hb)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc (lower row15) (upperPoint row15))]
      (fun t => 4*boxWeight t*q80 4341968680965807) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (hw t ht)) (by norm_num [q80])
  have hb := hm.trans (setIntegral_mono_set hg hnonneg hsub.eventuallyLE)
  change (∫ t in compactRegion ∩ Icc (lower row15) (upperPoint row15),compactKernel t) ≤
    ∫ t in Icc (lower row15) (upperPoint row15), 4*boxWeight t*q80 4341968680965807 at hb
  rw [← row15_region,integral_mul_const,integral_const_mul,hmass] at hb
  have hm : boxMass (lower row15) (upperPoint row15) =
      logX row15*logY row15*((right row15 : ℝ)-(left row15 : ℝ)) := by
    norm_num [boxMass,lower,upperPoint,logX,logY,zMass,left,right,row15,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  rw [hm] at hb
  have hi := row15_inner_le
  have hxp : 0 ≤ logX row15 :=
    (Real.log_pos ((one_lt_div (row15_pos 0)).2 (row15_width 0))).le
  have hyp : 0 ≤ logY row15 :=
    (Real.log_pos ((one_lt_div (row15_pos 1)).2 (row15_width 1))).le
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 4*logX row15*logY row15 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hwhole : (∫ t in leafRegion row15,compactKernel t) ≤
      4*logX row15*logY row15*
        (((right row15 : ℝ)-(left row15 : ℝ))*q80 4341968680965807) := by
    nlinarith only [hb]
  have hr := outer_rounding_sound leaf0 true 38630362268565331
    (by intro i; fin_cases i <;> norm_num [lower,leaf0])
    (by intro i; fin_cases i <;> norm_num [lower,upperPoint,leaf0])
    (by norm_num)
  rw [tailLeaf_literal] at hr
  change 2*logX leaf0*logY leaf0*q80 38630362268565331 ≤
    q80 16125661723914382 at hr
  have hlog := mul_le_mul row15_logX_le row15_logY_le hyp
    (hxp.trans row15_logX_le)
  have hinner : 0 ≤ q80 38630362268565331 := by norm_num [q80]
  calc
    (∫ t in leafRegion row15,compactKernel t) ≤
        4*logX row15*logY row15*(9*q80 38630362268565331) :=
      hwhole.trans hscale
    _ = (logX row15*logY row15)*(36*q80 38630362268565331) := by ring
    _ ≤ (logY leaf0*logY leaf0)*(36*q80 38630362268565331) :=
      mul_le_mul_of_nonneg_right hlog (mul_nonneg (by norm_num) hinner)
    _ = 18*(2*logX leaf0*logY leaf0*q80 38630362268565331) := by
      change _ = 18*(2*logY leaf0*logY leaf0*q80 38630362268565331)
      ring
    _ ≤ 18*q80 16125661723914382 :=
      mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = q80 290261911030458876 := by norm_num [q80]

end
end ImbalancedChen.P2OriginalCompactPrimitive2DRow15D9

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DRow15D9.originalRow15_numeric
