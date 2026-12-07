import ImbalancedChen.P2OriginalCompactPrimitive2DLeaf
import ImbalancedChen.P2OriginalCompactPrimitive2DQueryTail

/-! The same first diagonal-fringe leaf as the original LeafPilot.
Every old and new proxy argument on this box is already above 12.
Use the accepted tail point directly, the original diagonal half theorem,
the exact box mass, and the original once-only outer rounding.
No primitive prefix is evaluated and no cross2048 leaf claim is made. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0Tail
noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore
open P2OriginalCompactPrimitive2DFringe
open P2OriginalCompactPrimitive2DOuter
open P2OriginalCompactPrimitive2DFringeOuter
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DQuery
open OriginalThirdBoxMomentsSourceOnly
open OriginalThirdCompactPartitionSourceOnly

/-- Literal rectangle and selected plane of the original LeafPilot. -/
def leaf0 : Rect :=
  ⟨1/100,1617/102400,1/100,1617/102400,1/100,1617/102400⟩
def pieces0 : List ZPiece :=
  [⟨1617/102400,basePlane,.base⟩]

def tailGap : ℤ := tailPoint.hi-tailPoint.lo
def tailInner : ℤ :=
  ⌈(right leaf0-left leaf0)*(tailGap:ℚ)⌉
def tailLeafCharge : ℤ := roundedBoxCharge leaf0 true tailInner

private theorem leaf0_pos : ∀ i, 0<lower leaf0 i := by
  intro i
  fin_cases i <;> norm_num [lower,leaf0]

private theorem leaf0_width : ∀ i, lower leaf0 i<upperPoint leaf0 i := by
  intro i
  fin_cases i <;> norm_num [lower,upperPoint,leaf0]

private theorem leaf0_cap : check leaf0 basePlane .base=true := by
  decide +kernel

theorem leaf0_region :
    leafRegion leaf0=compactRegion ∩ Icc (lower leaf0) (upperPoint leaf0) := by
  rw [leaf_eq_slab]
  have hz : zmax leaf0=(1617:ℚ)/102400 := by norm_num [zmax,leaf0]
  rw [hz]
  rfl

theorem tailGap_nonneg : 0≤tailGap := by
  have ht := tailPoint_sound (s := (12:ℝ)) (le_refl 12)
  have hq : q80 tailPoint.lo≤q80 tailPoint.hi := ht.1.trans ht.2
  unfold q80 at hq
  have hpow : (0:ℝ)<(2:ℝ)^80 := by positivity
  have hi : (tailPoint.lo:ℝ)≤(tailPoint.hi:ℝ) :=
    (div_le_div_iff_of_pos_right hpow).mp hq
  unfold tailGap
  exact sub_nonneg.mpr (by exact_mod_cast hi)

private theorem q80_tailGap :
    q80 tailGap=q80 tailPoint.hi-q80 tailPoint.lo := by
  unfold q80 tailGap
  push_cast
  ring

/-- Actual selected proxy on the whole original leaf box. The original
cap comparison is used only on its valid ordered domain by the imported
diagonal theorem; this proxy bound is valid on the full square. -/
theorem leaf0_proxy_gap (t : BoxPoint)
    (ht : t∈Icc (lower leaf0) (upperPoint leaf0)) :
    0≤proxyGap basePlane (t 0) (t 1) (t 2)⁻¹ ∧
      proxyGap basePlane (t 0) (t 1) (t 2)⁻¹≤q80 tailGap := by
  have hz : (0:ℝ)<t 2 := (leaf0_pos 2).trans_le (ht.1 2)
  have hl : (left leaf0:ℝ)≤(t 2)⁻¹ := by
    simpa only [left,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le hz (show t 2≤(leaf0.z1:ℝ) from ht.2 2)
  have hh : (t 2)⁻¹≤(right leaf0:ℝ) := by
    simpa only [right,Rat.cast_inv,one_div] using
      one_div_le_one_div_of_le
        (show (0:ℝ)<(leaf0.z0:ℝ) from leaf0_pos 2)
        (show (leaf0.z0:ℝ)≤t 2 from ht.1 2)
  have ha := proxy_arguments leaf0 basePlane .base leaf0_cap
    (by norm_num [leaf0] : 0<leaf0.z0)
    (by norm_num [leaf0] : leaf0.z0≤leaf0.z1)
    (show t 0∈Icc (leaf0.x0:ℝ) (leaf0.x1:ℝ) from ⟨ht.1 0,ht.2 0⟩)
    (show t 1∈Icc (leaf0.y0:ℝ) (leaf0.y1:ℝ) from ⟨ht.1 1,ht.2 1⟩)
    (show (t 2)⁻¹∈Icc (left leaf0:ℝ) (right leaf0:ℝ) from ⟨hl,hh⟩)
  have hA : (0:ℝ)≤(A0 leaf0 basePlane:ℝ) := by
    norm_num [A0,leaf0,basePlane]
  have hbase : (12:ℝ)≤(A0 leaf0 basePlane:ℝ)*(left leaf0:ℝ)+(C0 basePlane:ℝ) := by
    norm_num [A0,C0,left,leaf0,basePlane]
  have hold : (12:ℝ)≤proxyOld basePlane (t 0) (t 1) (t 2)⁻¹ :=
    hbase.trans ((add_le_add (mul_le_mul_of_nonneg_left hl hA)
      (le_refl (C0 basePlane:ℝ))).trans ha.1)
  have hnew : (12:ℝ)≤proxyNew (t 0) (t 1) (t 2)⁻¹ := hold.trans ha.2.1
  constructor
  · exact sub_nonneg.mpr (monotone_actualExtendedThirdLowerFactor ha.2.1)
  · rw [q80_tailGap]
    exact sub_le_sub (tailPoint_sound hnew).2 (tailPoint_sound hold).1

private theorem leaf0_weight_nonneg (t : BoxPoint)
    (ht : t∈Icc (lower leaf0) (upperPoint leaf0)) : 0≤boxWeight t := by
  have hx := (leaf0_pos 0).trans_le (ht.1 0)
  have hy := (leaf0_pos 1).trans_le (ht.1 1)
  have hz := (leaf0_pos 2).trans_le (ht.1 2)
  unfold boxWeight
  positivity

/-- The outer mass is the existing exact dx/x dy/y dz/z^2 mass. -/
theorem leaf0_proxy_integral :
    (∫ t in Icc (lower leaf0) (upperPoint leaf0),proxyKernel basePlane t)≤
      4*boxMass (lower leaf0) (upperPoint leaf0)*q80 tailGap := by
  have hc (i : Fin 3) :
      ContinuousOn (fun t : BoxPoint=>t i) (Icc (lower leaf0) (upperPoint leaf0)) :=
    (continuous_apply i).continuousOn
  have hn (i : Fin 3) (t : BoxPoint)
      (ht : t∈Icc (lower leaf0) (upperPoint leaf0)) : t i≠0 :=
    ((leaf0_pos i).trans_le (ht.1 i)).ne'
  have hW : IntegrableOn boxWeight (Icc (lower leaf0) (upperPoint leaf0)) := by
    have hcont : ContinuousOn boxWeight (Icc (lower leaf0) (upperPoint leaf0)) :=
      ((continuousOn_const.div (hc 0) (hn 0)).mul
        (continuousOn_const.div (hc 1) (hn 1))).mul
        (continuousOn_const.div ((hc 2).pow 2) (fun t ht=>pow_ne_zero 2 (hn 2 t ht)))
    exact hcont.integrableOn_compact isCompact_Icc
  have hnonneg : 0≤ᵐ[volume.restrict (Icc (lower leaf0) (upperPoint leaf0))]
      proxyKernel basePlane := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold proxyKernel
    exact mul_nonneg (mul_nonneg (by norm_num) (leaf0_weight_nonneg t ht))
      (leaf0_proxy_gap t ht).1
  have hbound : proxyKernel basePlane ≤ᵐ[volume.restrict
      (Icc (lower leaf0) (upperPoint leaf0))]
      (fun t=>4*boxWeight t*q80 tailGap) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_le_mul_of_nonneg_left (leaf0_proxy_gap t ht).2
      (mul_nonneg (by norm_num) (leaf0_weight_nonneg t ht))
  have hm := integral_mono_of_nonneg hnonneg
    ((hW.const_mul 4).mul_const (q80 tailGap)) hbound
  rw [integral_mul_const,integral_const_mul,
    integral_boxWeight (lower leaf0) (upperPoint leaf0) leaf0_pos
      (fun i=>(leaf0_width i).le)] at hm
  exact hm

private theorem leaf0_mass :
    boxMass (lower leaf0) (upperPoint leaf0)=
      logX leaf0*logY leaf0*((right leaf0:ℝ)-(left leaf0:ℝ)) := by
  norm_num [boxMass,lower,upperPoint,logX,logY,zMass,left,right,leaf0,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

theorem tailInner_nonneg : 0≤tailInner := by
  have hg : (0:ℚ)≤(tailGap:ℚ) := by exact_mod_cast tailGap_nonneg
  have hw : (0:ℚ)≤right leaf0-left leaf0 := by norm_num [right,left,leaf0]
  have hh := (mul_nonneg hw hg).trans
    (Int.le_ceil ((right leaf0-left leaf0)*(tailGap:ℚ)))
  exact_mod_cast hh

theorem tailInner_sound :
    ((right leaf0:ℝ)-(left leaf0:ℝ))*q80 tailGap≤q80 tailInner := by
  have hc : (((right leaf0-left leaf0)*(tailGap:ℚ):ℚ):ℝ)≤(tailInner:ℝ) := by
    exact_mod_cast (Int.le_ceil ((right leaf0-left leaf0)*(tailGap:ℚ)))
  have hh := div_le_div_of_nonneg_right hc (by positivity : (0:ℝ)≤(2:ℝ)^80)
  push_cast at hh
  unfold q80
  calc
    _ = (((right leaf0:ℝ)-(left leaf0:ℝ))*(tailGap:ℝ))/(2:ℝ)^80 := by ring
    _ ≤ _ := hh

/-- Full numerical-endpoint interface for the SAME physical leaf, with
only the existing tail point and log-width values left to evaluate.
This is a tail shortcut, not equality to the old boxCharge expression. -/
theorem leaf0_tail_bound :
    (∫ t in leafRegion leaf0,compactKernel t)≤q80 tailLeafCharge := by
  have hd := diagonal_half_proxy_sound leaf0 basePlane .base leaf0_cap
    leaf0_pos leaf0_width rfl rfl (fun _=>rfl)
  rw [←leaf0_region] at hd
  have hb := leaf0_proxy_integral
  rw [leaf0_mass] at hb
  have hxp : 0≤logX leaf0 :=
    (Real.log_pos ((one_lt_div (leaf0_pos 0)).2 (leaf0_width 0))).le
  have hyp : 0≤logY leaf0 :=
    (Real.log_pos ((one_lt_div (leaf0_pos 1)).2 (leaf0_width 1))).le
  have hscale := mul_le_mul_of_nonneg_left tailInner_sound
    (show 0≤2*logX leaf0*logY leaf0 from
      mul_nonneg (mul_nonneg (by norm_num) hxp) hyp)
  have hround := outer_rounding_sound leaf0 true tailInner
    leaf0_pos leaf0_width tailInner_nonneg
  change 2*logX leaf0*logY leaf0*q80 tailInner≤q80 tailLeafCharge at hround
  have hwhole :
      (∫ t in leafRegion leaf0,compactKernel t)≤
        2*logX leaf0*logY leaf0*
          (((right leaf0:ℝ)-(left leaf0:ℝ))*q80 tailGap) := by
    nlinarith only [hd,hb]
  exact hwhole.trans (hscale.trans hround)

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0Tail

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0Tail.leaf0_proxy_gap
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLeaf0Tail.leaf0_tail_bound
