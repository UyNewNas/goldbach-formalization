import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
SOURCE_ONLY until replayed. F096: exact full-fibre primitive, extending
the original constant-Z inner-fibre evaluation to the moving upper wall u.
No numerical endpoint, arithmetic count or pointwise majorant is assumed.
-/
namespace ImbalancedChen.F096FullFibre

noncomputable section
open MeasureTheory Set
open scoped Interval

def profile (a u : ℝ) : ℝ :=
  (1/u) * (1/a - (1+Real.log (u/a))/u)

def primitive (a u : ℝ) : ℝ :=
  Real.log u / a + (Real.log u - Real.log a + 2)/u

theorem hasDerivAt_primitive {a u : ℝ} (ha : 0<a) (hu : 0<u) :
    HasDerivAt (primitive a) (profile a u) u := by
  have hl := Real.hasDerivAt_log hu.ne'
  have hd := (hl.div_const a).add
    (((hl.sub_const (Real.log a)).add_const 2).div (hasDerivAt_id u) hu.ne')
  apply hd.congr_deriv
  dsimp [profile]
  rw [Real.log_div hu.ne' ha.ne']
  field_simp [ha.ne',hu.ne'] <;> ring

theorem intervalIntegrable_profile {a l r : ℝ}
    (ha : 0<a) (hl : 0<l) (hlr : l≤r) :
    IntervalIntegrable (profile a) volume l r := by
  have hp : ∀ u ∈ uIcc l r, 0<u := by
    intro u hu
    rw [uIcc_of_le hlr] at hu
    exact hl.trans_le hu.1
  unfold profile
  apply ContinuousOn.intervalIntegrable
  apply (continuousOn_const.div continuousOn_id (fun u hu => (hp u hu).ne')).mul
  apply continuousOn_const.sub
  exact (continuousOn_const.add ((continuousOn_id.div_const a).log
    (fun u hu => (div_pos (hp u hu) ha).ne'))).div continuousOn_id
      (fun u hu => (hp u hu).ne')

theorem integral_profile {a l r : ℝ} (ha : 0<a) (hl : 0<l) (hlr : l≤r) :
    (∫ u in l..r, profile a u) =
      Real.log (r/l)/a + (Real.log (r/a)+2)/r - (Real.log (l/a)+2)/l := by
  have hr := hl.trans_le hlr
  have hd : ∀ u ∈ uIcc l r, HasDerivAt (primitive a) (profile a u) u := by
    intro u hu
    rw [uIcc_of_le hlr] at hu
    exact hasDerivAt_primitive ha (hl.trans_le hu.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_profile ha hl hlr)]
  unfold primitive
  rw [Real.log_div hr.ne' hl.ne', Real.log_div hr.ne' ha.ne',
    Real.log_div hl.ne' ha.ne']
  ring

end
end ImbalancedChen.F096FullFibre
