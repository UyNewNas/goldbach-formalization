import ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Core
import ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Fringe
import ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter
import Batteries.Tactic.OpenPrivate

/-! The original off-diagonal F031 outer consumer with fixed Local256
inner charges. The original core mean and paired fringe branches remain.
All physical geometry, logarithmic mass, Fubini identity, nonnegativity,
and the actual coefficient four are reused from accepted suppliers. -/
namespace ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Outer

noncomputable section
open Set MeasureTheory
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactPrimitive2DCore (lower upperPoint probability newAvg oldAvg)
open P2OriginalCompactPrimitive2DFringe (left right proxyGap)
open P2OriginalCompactPrimitive2DLogMoments (logGuard)
open P2OriginalCompactPrimitive2DOuter
  (logX logY proxyKernel proxyKernel_integral_eq actual_kernel_le_proxy)
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DLocal256Core
  (actualCoreCharge actual_core_proxy_mean_sound actualCoreCharge_nonneg)
open P2OriginalCompactPrimitive2DLocal256Fringe
  (fringeCharge fringe_proxy_sound fringeCharge_nonneg)
open OriginalThirdBoxMomentsSourceOnly
open OriginalThirdCompactPartitionSourceOnly

open private avg_eq gap_joint_cont gap_bound proxyKernel_integrable
  proxyKernel_nonneg from ImbalancedChen.P2OriginalCompactPrimitive2DFringeOuter

/-- Average the fixed Local256 fringe bound under the original logarithmic
probability measure. The analytic Fubini helpers are unchanged. -/
theorem fringe_avg_sound (R : Rect) (p : Plane) (w : Witness)
    (hc : check R p w=true)
    (hp : ∀ i,0<lower R i) (hw : ∀ i,lower R i<upperPoint R i) :
    (∫ r in (left R:ℝ)..(right R:ℝ),newAvg R r-oldAvg R p r) ≤
      q80 (fringeCharge R p) := by
  let : IsProbabilityMeasure (probability R) := boxProbability_isProbability _ _ hp hw
  have hz : 0<R.z0 := by exact_mod_cast (show (0:ℝ)<(R.z0:ℝ) from hp 2)
  have hzz : R.z0≤R.z1 := by
    exact_mod_cast (show (R.z0:ℝ)≤(R.z1:ℝ) from (hw 2).le)
  have hlh : left R≤right R := by
    simpa only [left,right,one_div] using one_div_le_one_div_of_le hz hzz
  have hlhR : (left R:ℝ)≤(right R:ℝ) := by exact_mod_cast hlh
  let ν : Measure ℝ := volume.restrict (Icc (left R:ℝ) (right R:ℝ))
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let g : ℝ→BoxPoint→ℝ := fun r t => proxyGap p (t 0) (t 1) r
  have hgi : Integrable (Function.uncurry g) (ν.prod (probability R)) := by
    apply Integrable.of_bound (C := 1) (gap_joint_cont p).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => gap_bound p (t.2 0) (t.2 1) t.1)
  have hswap := integral_integral_swap hgi
  have houter : Integrable (fun t : BoxPoint => ∫ r,g r t ∂ν) (probability R) :=
    hgi.integral_prod_right
  have hm : (∫ t : BoxPoint,(∫ r,g r t ∂ν) ∂probability R)≤q80 (fringeCharge R p) := by
    have hh := integral_mono_ae houter (integrable_const (q80 (fringeCharge R p))) (by
      filter_upwards [boxProbability_ae_mem (lower R) (upperPoint R)] with t ht
      have hh := fringe_proxy_sound R p w hc hz hzz
        (show t 0∈Icc (R.x0:ℝ) (R.x1:ℝ) from ⟨ht.1 0,ht.2 0⟩)
        (show t 1∈Icc (R.y0:ℝ) (R.y1:ℝ) from ⟨ht.1 1,ht.2 1⟩)
      change (∫ r in Icc (left R:ℝ) (right R:ℝ),proxyGap p (t 0) (t 1) r)≤_
      rwa [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hlhR])
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hh
  rw [intervalIntegral.integral_of_le hlhR,←integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ r,(∫ t,g r t ∂probability R) ∂ν := by
      apply integral_congr_ae
      filter_upwards with r
      exact avg_eq R p r hp hw
    _ = _ := hswap
    _ ≤ _ := hm

def pieceCharge (R : Rect) (p : Plane) (isCore : Bool) : ℤ :=
  if isCore then actualCoreCharge R p else fringeCharge R p

theorem pieceCharge_nonneg (R : Rect) (p : Plane) (isCore : Bool) :
    0≤pieceCharge R p isCore := by
  cases isCore
  · exact fringeCharge_nonneg R p
  · exact actualCoreCharge_nonneg R p

private theorem piece_proxy_physical_sound (R : Rect) (p : Plane) (w : Witness)
    (isCore : Bool) (hc : check R p w=true)
    (hp : ∀ i,0<lower R i) (hw : ∀ i,lower R i<upperPoint R i)
    (hcore : isCore=true → (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (hx : logGuard R.x0 R.x1) (hy : logGuard R.y0 R.y1) :
    (∫ t in Icc (lower R) (upperPoint R),proxyKernel p t) ≤
      4*logX R*logY R*q80 (pieceCharge R p isCore) := by
  rw [proxyKernel_integral_eq R p hp hw]
  have hxpos : 0<logX R := Real.log_pos ((one_lt_div (hp 0)).2 (hw 0))
  have hypos : 0<logY R := Real.log_pos ((one_lt_div (hp 1)).2 (hw 1))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases isCore
  · exact fringe_avg_sound R p w hc hp hw
  · exact actual_core_proxy_mean_sound R p w hc hp hw (hcore rfl) hx hy

/-- Both branches bound the unchanged actual compact-region integral.
Only the already nonnegative proxy is enlarged to the rectangular box. -/
theorem piece_physical_sound (R : Rect) (p : Plane) (w : Witness)
    (isCore : Bool) (hc : check R p w=true)
    (hp : ∀ i,0<lower R i) (hw : ∀ i,lower R i<upperPoint R i)
    (hcore : isCore=true → (R.x1:ℝ)+(R.y1:ℝ)+3*(R.z1:ℝ)≤thirdPrefixTheta)
    (hx : logGuard R.x0 R.x1) (hy : logGuard R.y0 R.y1) :
    (∫ t in compactRegion ∩ Icc (lower R) (upperPoint R),compactKernel t) ≤
      4*logX R*logY R*q80 (pieceCharge R p isCore) := by
  let S := compactRegion ∩ Icc (lower R) (upperPoint R)
  have hs : MeasurableSet S := measurableSet_compactRegion.inter measurableSet_Icc
  have ha : IntegrableOn compactKernel S := integrableOn_compactKernel.mono_set inter_subset_left
  have hpi := proxyKernel_integrable R p hp
  have hsub : S⊆Icc (lower R) (upperPoint R) := inter_subset_right
  have hm := setIntegral_mono_on ha (hpi.mono_set hsub) hs (fun t ht =>
    actual_kernel_le_proxy R p w hc hp ht.2 ht.1.1.1.2.2.1 ht.1.1.1.2.2.2.1)
  have hnn : 0≤ᵐ[volume.restrict (Icc (lower R) (upperPoint R))] proxyKernel p := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact proxyKernel_nonneg R p w hc hp hw ht
  exact hm.trans ((setIntegral_mono_set hpi hnn hsub.eventuallyLE).trans
    (piece_proxy_physical_sound R p w isCore hc hp hw hcore hx hy))

end
end ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Outer

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Outer.piece_physical_sound
