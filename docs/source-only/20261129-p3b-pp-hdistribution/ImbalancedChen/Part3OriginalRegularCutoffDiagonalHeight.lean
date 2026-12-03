import ImbalancedChen.Part3ActualUnitBandHeightWindow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The original cutoff diagonal density and its limiting height mass. -/
noncomputable section
namespace ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113
open Real Set MeasureTheory Filter
open scoped Topology
open ActualUnitBandHeightSeeds20261112 (window window_bounds window_eventually)

def density (a : ℝ) := π^2*exp (-(4*π)*a)
def height (j : ℕ) := ∫ a in Ioi (0:ℝ),(window j (log (2*π*a)))^2*density a

theorem density_integrable : IntegrableOn density (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (show -(4*π)<0 by linarith only [pi_pos]) 0).const_mul _

theorem density_total : (∫ a in Ioi (0:ℝ),density a)=π/4 := by
  dsimp only [density]
  rw [integral_const_mul,integral_exp_mul_Ioi (show -(4*π)<0 by linarith only [pi_pos]) 0,
    mul_zero,exp_zero]
  field_simp [pi_ne_zero]

theorem height_limit : Tendsto height atTop (𝓝 (π/4)) := by
  rw [←density_total]
  apply tendsto_integral_of_dominated_convergence density
  · intro j
    have hlog : Measurable (fun a : ℝ => log (2*π*a)) :=
      Real.measurable_log.comp (measurable_const.mul measurable_id)
    have hminus := Real.smoothTransition.continuous.measurable.comp
      (measurable_const.sub hlog : Measurable (fun a : ℝ => (j : ℝ)+1-log (2*π*a)))
    have hplus := Real.smoothTransition.continuous.measurable.comp
      (measurable_const.add hlog : Measurable (fun a : ℝ => (j : ℝ)+1+log (2*π*a)))
    have hdensity : Measurable density := by
      unfold density
      fun_prop
    exact (((hminus.mul hplus).pow_const 2).mul hdensity).aestronglyMeasurable
  · exact density_integrable
  · intro j
    filter_upwards with a
    have h := window_bounds j (log (2*π*a))
    have cap := pow_le_pow_left₀ h.1 h.2 2
    rw [one_pow] at cap
    have d : 0≤density a := by unfold density;positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) d)]
    exact mul_le_of_le_one_left d cap
  · exact ae_of_all _ (fun a => tendsto_const_nhds.congr'
      ((window_eventually (log (2*π*a))).mono (fun j h => by simp only [h,one_pow,one_mul])))

end ImbalancedChen.Part3.OriginalRegularCutoffDiagonal20261113
end
