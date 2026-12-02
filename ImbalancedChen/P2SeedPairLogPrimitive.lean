import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace ImbalancedChen.P2SeedPairLogPrimitive

open Set MeasureTheory
open scoped Interval

/-- Logarithmic primitive for an ordinary seed pair on a positive affine slice. -/
theorem pair_inner_log_integral {u l r : ℝ}
    (hu : 0<u) (hl : 0<l) (hlr : l≤r) (hr : r<1-u) :
    (∫ v in Ioo l r,1/(u*v*(1-u-v)))=
      (1/(u*(1-u)))*Real.log (r*(1-u-l)/(l*(1-u-r))) := by
  have hr0 := hl.trans_le hlr
  have hA : 0<1-u := hr0.trans hr
  have hAl : 0<1-u-l := by linarith only [hlr,hr]
  have hAr : 0<1-u-r := by linarith only [hr]
  let F := fun v : ℝ => (Real.log v-Real.log (1-u-v))/(u*(1-u))
  have hc : ContinuousOn (fun v : ℝ => 1/(u*v*(1-u-v))) (Icc l r) := by
    apply continuousOn_const.div
    · fun_prop
    · intro v hv
      exact (mul_pos (mul_pos hu (hl.trans_le hv.1)) (by linarith [hv.2] : 0<1-u-v)).ne'
  have hd : ∀ v ∈ uIcc l r,HasDerivAt F (1/(u*v*(1-u-v))) v := by
    intro v hv
    rw [uIcc_of_le hlr] at hv
    have hv0 := hl.trans_le hv.1
    have hAv : 0<1-u-v := by linarith only [hv.2,hr]
    have hlog2 := ((hasDerivAt_const v (1-u)).sub (hasDerivAt_id v)).log hAv.ne'
    have hderiv := ((Real.hasDerivAt_log hv0.ne').sub hlog2).div_const (u*(1-u))
    apply hderiv.congr_deriv
    simp only [Pi.sub_apply, id_eq]
    field_simp [hu.ne',hA.ne',hv0.ne',hAv.ne']
    ring
  rw [restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hlr)]
  have hlog : (Real.log r-Real.log (1-u-r))-(Real.log l-Real.log (1-u-l))=
      Real.log (r*(1-u-l)/(l*(1-u-r))) := by
    rw [Real.log_div (mul_ne_zero hr0.ne' hAl.ne') (mul_ne_zero hl.ne' hAr.ne'),
      Real.log_mul hr0.ne' hAl.ne',Real.log_mul hl.ne' hAr.ne']
    ring
  dsimp only [F]
  rw [← sub_div,hlog]
  ring

end ImbalancedChen.P2SeedPairLogPrimitive
