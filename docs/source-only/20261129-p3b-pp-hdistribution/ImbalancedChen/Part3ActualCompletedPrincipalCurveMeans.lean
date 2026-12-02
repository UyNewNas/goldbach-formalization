import ImbalancedChen.Part3ActualCompletedPrincipalSpatialAll
import ImbalancedChen.Part3ActualCompletedCharacterCurveMeans

/-! Analyticity of the literal conductor-one compact-curve mean off the
two genuine poles, including the removable central parameter. -/

namespace ImbalancedChen.Part3.ActualCompletedCurveMeans20261110

noncomputable section
open Complex Set Metric MeasureTheory
open scoped Topology UpperHalfPlane
open CompletedActualEisensteinIdentity20261025a CompletedParameterDiskHeightValues20261026b
open FiniteMeasureCauchyParameterIntegral20261026b

private theorem pole_complement_open : IsOpen (({0, 1} : Set ℂ)ᶜ) := by
  have h : ({0, 1} : Set ℂ) = ({0} : Set ℂ) ∪ {1} := by
    ext z
    simp [or_comm]
  rw [h]
  exact (isClosed_singleton.union isClosed_singleton).isOpen_compl

private theorem principal_regular_disk (u : ℂ) (hu : u ∈ ({0, 1} : Set ℂ)ᶜ) :
    ∃ R : ℝ, 0 < R ∧ closedBall u R ⊆ ({0, 1} : Set ℂ)ᶜ ∧
      ∀ v ∈ sphere u R, v ≠ 1 / 2 := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp pole_complement_open u hu
  have hclosed (R : ℝ) (hR : R ≤ ε / 2) : closedBall u R ⊆ ({0, 1} : Set ℂ)ᶜ :=
    (closedBall_subset_ball (lt_of_le_of_lt hR (half_lt_self hε))).trans hsub
  by_cases hc : u = 1 / 2
  · refine ⟨ε / 2, half_pos hε, hclosed _ le_rfl, ?_⟩
    intro v hv he
    rw [hc, he] at hv
    have hv' := mem_sphere.mp hv
    simp only [dist_self] at hv'
    linarith
  · let R := min (ε / 2) (dist u (1 / 2 : ℂ) / 2)
    have hR : 0 < R := lt_min (half_pos hε) (half_pos (dist_pos.mpr hc))
    refine ⟨R, hR, hclosed _ (min_le_left _ _), ?_⟩
    intro v hv he
    have hv' := mem_sphere.mp hv
    rw [he, dist_comm] at hv'
    have hle : R ≤ dist u (1 / 2 : ℂ) / 2 := min_le_right _ _
    linarith [dist_pos.mpr hc]

theorem principal_curve_analytic (Z : ℝ → ℍ) (hZ : Continuous Z) :
    AnalyticOnNhd ℂ (curveMean Z completedActualEisenstein) ({0, 1} : Set ℂ)ᶜ := by
  apply DifferentiableOn.analyticOnNhd _ pole_complement_open
  intro u hu
  obtain ⟨R,hR,hsub,hsphere⟩ := principal_regular_disk u hu
  obtain ⟨a,b,ha,hab,hband⟩ := curve_height hZ
  have hpoles (v : ℂ) (hv : v ∈ closedBall u R) : v ≠ 0 ∧ v ≠ 1 :=
    by simpa using hsub hv
  obtain ⟨C,hC,hbound⟩ := exists_completedFourier_disk_height_bound u hR ha hab hpoles hsphere
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have HD := hasDerivAt_original_integral_of_disk_bound (μ := μ)
    (fun v x => completedActualEisenstein v (Z x)) u hR hC
    (fun v => ((completed_principal_spatial v).comp hZ).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun x v hv =>
      (completedActualEisenstein_analyticOnNhd (Z x) v
        (hsub (ball_subset_closedBall hv))).differentiableAt)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      intro v hv
      exact hbound v (ball_subset_closedBall hv) (Z x).im (hband x ⟨hx.1.le,hx.2⟩) (Z x).re)
  have hmean : curveMean Z completedActualEisenstein =
      fun v : ℂ => ∫ x, completedActualEisenstein v (Z x) ∂μ := by
    funext v
    exact intervalIntegral.integral_of_le zero_le_one
  rw [hmean]
  exact HD.2.differentiableAt.differentiableWithinAt

end
end ImbalancedChen.Part3.ActualCompletedCurveMeans20261110
