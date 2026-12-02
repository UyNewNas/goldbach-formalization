import ImbalancedChen.Part3ActualCompactHeightMellinMoments
import ImbalancedChen.Part3FiniteMeasureCauchyParameterIntegral

/-! Entirety of the actual compact-height Mellin integral and the same
physical moment. The original moment and `HeightSeed` are reused. -/
namespace ImbalancedChen.Part3.ActualIncompleteMellinFactors20261110

noncomputable section
open Set Filter Topology MeasureTheory Complex Metric
open ActualInfinityCuspAnnihilator20261026b ActualIncompleteEisensteinTransform20261110
open FiniteMeasureCauchyParameterIntegral20261026b
open private conjugateSeed moment_eq_laplace from ImbalancedChen.Part3ActualCompactHeightMellinMoments

theorem heightMellin_entire (ψ : HeightSeed) : Differentiable ℂ (heightMellin ψ) := by
  let K := Real.log '' tsupport ψ.toFun
  let F (v : ℂ) (u : ℝ) := Complex.exp (-v*(u : ℂ))*ψ.toFun (Real.exp u)
  have hK : IsCompact K := ψ.compact.image_of_continuousOn
    (fun y hy => (Real.continuousAt_log (ψ.positive hy).ne').continuousWithinAt)
  have H : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    exact ((continuous_fst.neg.mul (Complex.continuous_ofReal.comp continuous_snd)).cexp).mul
      (ψ.continuous.comp (Real.continuous_exp.comp continuous_snd))
  have R : heightMellin ψ = fun v => ∫ u in K,F v u := by
    funext v
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have e : ψ.toFun (Real.exp u) = 0 := by
      by_contra hn
      exact hu ⟨Real.exp u,subset_tsupport _ hn,Real.log_exp u⟩
    simp [F,e]
  rw [R]
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  intro s
  obtain ⟨B,hB⟩ := ((isCompact_closedBall s 1).prod hK).exists_bound_of_continuousOn H.continuousOn
  apply (hasDerivAt_original_integral_of_disk_bound F s (R := 1) (C := max B 1) zero_lt_one
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _ _ _).2.differentiableAt
  · intro v
    exact (H.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · apply ae_of_all
    intro u v _
    unfold F
    fun_prop
  · filter_upwards [ae_restrict_mem hK.measurableSet] with u hu
    intro v hv
    exact (hB (v,u) ⟨ball_subset_closedBall hv,hu⟩).trans (le_max_left _ _)

theorem moment_entire (ψ : HeightSeed) : Differentiable ℂ (moment ψ) := by
  rw [show moment ψ = fun s => heightMellin (conjugateSeed ψ) (1-s) from funext (moment_eq_laplace ψ)]
  exact (heightMellin_entire _).comp (differentiable_const _ |>.sub differentiable_id)

end
end ImbalancedChen.Part3.ActualIncompleteMellinFactors20261110
