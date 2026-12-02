import ImbalancedChen.Part3ActualCompletedPrincipalMeromorphic
import ImbalancedChen.Part3ActualPrincipalCompletionScale
import Mathlib.Analysis.Complex.AbsMax

/-! Spatial continuity of the literal completed principal family at
every complex parameter, and its uniform bound on compact parameter
disks and positive height bands. -/

namespace ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence

noncomputable section

theorem nonzeroFrequencyPair_norm_bound (M : ℕ) {a : ℝ} (ha : 0 < a)
    (n : ℕ) {s : ℂ} (hs : |s.re| ≤ (M : ℝ)) {y : ℝ} (hy : a ≤ y) (x : ℝ) :
    ‖nonzeroFrequencyPair n s y x‖ ≤ 2 * majorant M a n := by
  unfold nonzeroFrequencyPair
  exact (norm_add_le _ _).trans (by
    have hp := fourierBesselTerm_norm_bound M ha n hs hy x
    have hn := fourierBesselTerm_norm_bound M ha n hs hy (-x)
    linarith)

end
end ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence

namespace ImbalancedChen.Part3.ActualCompletedCurveMeans20261110

noncomputable section

open Set Complex
open scoped Topology UpperHalfPlane
open ComplexOrderKBridgeSourceOnly
open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence
open CompletedEisensteinReflection20261025a CompletedEisensteinCentralHeight
open ContinuedFourierNonconstantMaass CompletedActualEisensteinIdentity20261025a

open private term_continuous constant_spatial from ImbalancedChen.Part3ActualPrincipalSpatialContinuity

private theorem nonzero_spatial_all (s : ℂ) :
    Continuous (fun z : ℍ => ∑' n : ℕ, nonzeroFrequencyPair n s z.im z.re) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let a := z.im / 2
  have ha : 0 < a := half_pos z.im_pos
  let M : ℕ := Nat.ceil |s.re|
  have hM : |s.re| ≤ (M : ℝ) := Nat.le_ceil _
  have hloc : ContinuousOn (fun w : ℍ => ∑' n : ℕ, nonzeroFrequencyPair n s w.im w.re)
      (UpperHalfPlane.im ⁻¹' Ioi a) := by
    apply continuousOn_tsum (fun n =>
      ((term_continuous n s _ UpperHalfPlane.continuous_re).add
        (term_continuous n s _ UpperHalfPlane.continuous_re.neg)).continuousOn)
      ((majorant_summable M ha).mul_left 2)
    intro n w hw
    exact nonzeroFrequencyPair_norm_bound M ha n hM (le_of_lt hw) w.re
  exact hloc.continuousAt (UpperHalfPlane.continuous_im.continuousAt
    (Ioi_mem_nhds (half_lt_self z.im_pos)))

theorem completed_principal_spatial (s : ℂ) : Continuous (completedActualEisenstein s) := by
  have hroot : Continuous (fun z : ℍ => (Real.sqrt z.im : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp UpperHalfPlane.continuous_im)
  exact (constant_spatial s).add ((continuous_const.mul hroot).mul (nonzero_spatial_all s))

end
end ImbalancedChen.Part3.ActualCompletedCurveMeans20261110

namespace ImbalancedChen.Part3.CompletedCompactParameterHeightValues20261026b
noncomputable section
open Set Complex Metric
open scoped Topology
open ImbalancedChen.Part3.CompletedEisensteinReflection20261025a
open ImbalancedChen.Part3.CompletedEisensteinMeromorphic20261025a
open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence

private def rawConstant (p : ℂ × ℝ) : ℂ :=
  completedRiemannZeta (2 * p.1) * (p.2 : ℂ) ^ p.1 +
    completedRiemannZeta (2 * p.1 - 1) * (p.2 : ℂ) ^ (1 - p.1)

/-- Joint continuity is proved for the literal two-Lambda expression on
its true regular locus; the central removable value is handled separately
by the maximum principle, rather than by a false totalized raw formula. -/
theorem rawConstant_continuousOn (K : Set ℂ) {a b : ℝ} (ha : 0 < a)
    (hK : ∀ s ∈ K, s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 1 / 2) :
    ContinuousOn rawConstant (K ×ˢ Icc a b) := by
  intro p hp
  have hy : 0 < p.2 := lt_of_lt_of_le ha hp.2.1
  have hz := hK p.1 hp.1
  have h20 : 2 * p.1 ≠ (0 : ℂ) := mul_ne_zero (by norm_num) hz.1
  have h21 : 2 * p.1 ≠ (1 : ℂ) := by
    intro h
    apply hz.2.2
    linear_combination (1 / 2 : ℂ) * h
  have hm0 : 2 * p.1 - 1 ≠ (0 : ℂ) := by
    intro h
    apply hz.2.2
    linear_combination (1 / 2 : ℂ) * h
  have hm1 : 2 * p.1 - 1 ≠ (1 : ℂ) := by
    intro h
    apply hz.2.1
    linear_combination (1 / 2 : ℂ) * h
  have hs1 : ContinuousAt (fun q : ℂ × ℝ => 2 * q.1) p := by fun_prop
  have hs2 : ContinuousAt (fun q : ℂ × ℝ => 2 * q.1 - 1) p := by fun_prop
  have hc1 : ContinuousAt (fun q : ℂ × ℝ => completedRiemannZeta (2 * q.1)) p :=
    ContinuousAt.comp' (differentiableAt_completedZeta h20 h21).continuousAt hs1
  have hc2 : ContinuousAt (fun q : ℂ × ℝ => completedRiemannZeta (2 * q.1 - 1)) p :=
    ContinuousAt.comp' (differentiableAt_completedZeta hm0 hm1).continuousAt hs2
  have hb : ContinuousAt (fun q : ℂ × ℝ => (q.2 : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp continuousAt_snd
  have hp1 := hb.cpow continuousAt_fst (Complex.ofReal_mem_slitPlane.mpr hy)
  have hp2 : ContinuousAt (fun q : ℂ × ℝ => (q.2 : ℂ) ^ (1 - q.1)) p :=
    hb.cpow (by fun_prop) (Complex.ofReal_mem_slitPlane.mpr hy)
  exact ((hc1.mul hp1).add (hc2.mul hp2)).continuousWithinAt

/-- A uniform bound for the ACTUAL completed family on an entire compact
parameter set and positive height band, with every horizontal point. -/
theorem exists_completedFourier_compact_height_bound (K : Set ℂ) (hK : IsCompact K)
    (M : ℕ) (hM : ∀ s ∈ K, |s.re| ≤ (M : ℝ)) {a b : ℝ}
    (ha : 0 < a) (_hab : a ≤ b)
    (hregular : ∀ s ∈ K, s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ y ∈ Icc a b, ∀ x : ℝ,
      ‖completedEisensteinFourier s y x‖ ≤ C := by
  obtain ⟨B, hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (rawConstant_continuousOn K ha hregular)
  let U : ℕ → ℝ := fun n => 2 * majorant M a n
  have hU : Summable U := (majorant_summable M ha).mul_left 2
  have hUn : ∀ n, 0 ≤ U n := by
    intro n
    exact (norm_nonneg (nonzeroFrequencyPair n (0 : ℂ) a 0)).trans
      (nonzeroFrequencyPair_norm_bound M ha n (by simp) le_rfl 0)
  have hmass : 0 ≤ ∑' n, U n := tsum_nonneg hUn
  let C := max B 0 + (2 * Real.sqrt b) * (∑' n, U n) + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro s hs y hy x
  have hypos : 0 < y := lt_of_lt_of_le ha hy.1
  have hc : ‖completedConstant y s‖ ≤ max B 0 := by
    rw [completedConstant_eq_raw y s (hregular s hs).2.2]
    exact (hB (s, y) ⟨hs, hy⟩).trans (le_max_left B 0)
  have hsum : ‖∑' n, nonzeroFrequencyPair n s y x‖ ≤ ∑' n, U n :=
    tsum_of_norm_bounded hU.hasSum (fun n =>
      nonzeroFrequencyPair_norm_bound M ha n (hM s hs) hy.1 x)
  have hfac : ‖(2 : ℂ) * (Real.sqrt y : ℂ)‖ = 2 * Real.sqrt y := by
    simp [Complex.norm_real, Real.norm_eq_abs, Real.sqrt_nonneg]
  calc
    ‖completedEisensteinFourier s y x‖ ≤ ‖completedConstant y s‖ +
        ‖(2 : ℂ) * (Real.sqrt y : ℂ)‖ * ‖∑' n, nonzeroFrequencyPair n s y x‖ := by
      unfold completedEisensteinFourier
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ max B 0 + (2 * Real.sqrt b) * (∑' n, U n) := by
      rw [hfac]
      exact add_le_add hc (mul_le_mul (by gcongr; exact hy.2) hsum
        (norm_nonneg _) (by positivity))
    _ ≤ C := by dsimp [C]; linarith

end
end ImbalancedChen.Part3.CompletedCompactParameterHeightValues20261026b

namespace ImbalancedChen.Part3.CompletedParameterDiskHeightValues20261026b
noncomputable section
open Set Complex Metric
open scoped Topology
open ImbalancedChen.Part3.CompletedEisensteinReflection20261025a
open ImbalancedChen.Part3.CompletedEisensteinMeromorphic20261025a
open ImbalancedChen.Part3.CompletedCompactParameterHeightValues20261026b

/-- Central interior parameters are permitted. The genuine poles must be
outside the closed disk, and its boundary must avoid the removable point. -/
theorem exists_completedFourier_disk_height_bound (u : ℂ) {R a b : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hab : a ≤ b)
    (hpoles : ∀ s ∈ closedBall u R, s ≠ 0 ∧ s ≠ 1)
    (hcircle : ∀ s ∈ sphere u R, s ≠ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ closedBall u R, ∀ y ∈ Icc a b, ∀ x : ℝ,
      ‖completedEisensteinFourier s y x‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_sphere u R).isBounded.exists_norm_le
  let M := Nat.ceil B
  have hM : ∀ s ∈ sphere u R, |s.re| ≤ (M : ℝ) := by
    intro s hs
    exact (Complex.abs_re_le_norm s).trans ((hB s hs).trans (Nat.le_ceil B))
  have hreg : ∀ s ∈ sphere u R, s ≠ 0 ∧ s ≠ 1 ∧ s ≠ 1 / 2 := by
    intro s hs
    have hp := hpoles s (sphere_subset_closedBall hs)
    exact ⟨hp.1, hp.2, hcircle s hs⟩
  obtain ⟨C, hC, hbound⟩ := exists_completedFourier_compact_height_bound
    (sphere u R) (isCompact_sphere u R) M hM ha hab hreg
  refine ⟨C, hC, ?_⟩
  intro s hs y hy x
  have hd : DifferentiableOn ℂ (fun w => completedEisensteinFourier w y x)
      (closedBall u R) := by
    intro w hw
    exact (completedEisensteinFourier_analyticAt (lt_of_lt_of_le ha hy.1) x
      (hpoles w hw).1 (hpoles w hw).2).differentiableAt.differentiableWithinAt
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball)
    (hd.diffContOnCl_ball Subset.rfl)
  · intro w hw
    rw [frontier_ball u hR.ne'] at hw
    exact hbound w hw y hy x
  · rwa [closure_ball u hR.ne']

end
end ImbalancedChen.Part3.CompletedParameterDiskHeightValues20261026b
