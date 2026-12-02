import ImbalancedChen.Part3ActualNativeHorocycleParameter
import ImbalancedChen.Part3ActualCriticalScatteringInitial
import ImbalancedChen.Part3ActualCriticalScatteringNativeReflection

/-! The continued scattering coefficient is determined by the original
Dirichlet series on the region of absolute convergence. Meromorphic
uniqueness propagates the native two-power constant term to all heights
on the critical line, even at t=0 where the two exponents coincide. -/
namespace ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110

noncomputable section
open Set Filter Topology Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualCompletedCurveMeans20261110 ActualNativeHorocycleParameter20261110
open ActualParabolicScatteringRows20261110 ActualNativeScatteringConstant20261110
open ActualYoungCriticalCusps20261110 ActualCharacterCuspExpansion20261110
open PrincipalRealPositiveC20261202 (horizontalPoint)
open Gamma0GeneralCuspUnitPeriod20261025a
open ActualCriticalCuspEvaluation20261110 ActualCriticalScatteringReciprocity20261110

private theorem mean_reg (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (y : ℝ) (hy : 0 < y) :
    MeromorphicOn (horocycleMean N hN g h y hy) ({0,1} : Set ℂ)ᶜ ∧
      ∀ s : ℂ, 1/2 ≤ s.re → s ≠ 1 → DifferentiableAt ℂ (horocycleMean N hN g h y hy) s := by
  apply native_curve_regularity
  change Continuous (fun x : ℝ => Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N hN h) •
    horizontalPoint y hy x)
  apply (continuous_const_smul _).comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ℝ => (⟨x,y⟩ : ℂ))
  have hxy : (fun x : ℝ => (⟨x,y⟩ : ℂ)) =
      fun x : ℝ => (x : ℂ) + (y : ℂ)*Complex.I := by
    funext x
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [hxy]
  exact Complex.continuous_ofReal.add_const _

private theorem incoming_entire (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (y : ℝ) (hy : 0 < y) :
    Differentiable ℂ (fun s => incoming N g h s y) := by
  classical
  by_cases H : nativeFrameOrbit N h = nativeFrameOrbit N g
  · simp only [incoming,if_pos H]
    exact fun _ => differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  · simp only [incoming,if_neg H]
    exact differentiable_const _

private theorem entire_merom {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    MeromorphicOn f ({0,1} : Set ℂ)ᶜ :=
  fun s _ => ((analyticOnNhd_univ_iff_differentiable.mpr hf) s (mem_univ s)).meromorphicAt

/-- An actual meromorphic continuation of the initial Gamma/Dirichlet
scattering entry, regular on the critical line and at the central point. -/
theorem continuedEntry_regularity (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ)) :
    MeromorphicOn (continuedEntry N hN g h) ({0,1} : Set ℂ)ᶜ ∧
      ∀ s : ℂ, 1/2 ≤ s.re → s ≠ 1 → DifferentiableAt ℂ (continuedEntry N hN g h) s := by
  obtain ⟨hm,hd⟩ := mean_reg N hN g h 1 zero_lt_one
  have hi := incoming_entire N g h 1 zero_lt_one
  exact ⟨hm.fun_sub (entire_merom hi),fun s hs h1 => (hd s hs h1).sub (hi s)⟩

/-- At every physical height, the outgoing amplitude is the very same
continued initial entry. Meromorphic uniqueness takes place away from
the two completed poles; actual regularity gives pointwise equality at
the original s, so a choice of pole-representative cannot decide it. -/
theorem actual_constant_term (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (u : ℂ) (hu : 1/2 ≤ u.re) (hu1 : u ≠ 1) (y : ℝ) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, cuspFamily N (nativeFrameOrbit N g) u
      (normalizedScaling N hN h • horizontalPoint y hy x)) =
        incoming N g h u y + continuedEntry N hN g h u*(y : ℂ)^(1-u) := by
  let G (s : ℂ) := incoming N g h s y + continuedEntry N hN g h s*(y : ℂ)^(1-s)
  obtain ⟨hm,hd⟩ := mean_reg N hN g h y hy
  obtain ⟨hσ,hσd⟩ := continuedEntry_regularity N hN g h
  have hI := incoming_entire N g h y hy
  have hP : Differentiable ℂ (fun s : ℂ => (y : ℂ)^(1-s)) := by
    intro s
    have h : DifferentiableAt ℂ (fun w : ℂ => 1-w) s :=
      (differentiableAt_const (c := (1 : ℂ)) (x := s)).sub differentiableAt_id
    exact h.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  have hG : MeromorphicOn G ({0,1} : Set ℂ)ᶜ :=
    (entire_merom hI).fun_add (hσ.fun_mul (entire_merom hP))
  have hu0 : u ≠ 0 := by
    intro e
    norm_num [e] at hu
  have hGc : ContinuousAt G u :=
    ((hI u).add ((hσd u hu hu1).mul (hP u))).continuousAt
  change horocycleMean N hN g h y hy u = G u
  refine eq_at_regular_of_initial hm hG ?_ hu0 hu1 (hd u hu hu1).continuousAt hGc
  intro s hs
  dsimp only [G]
  rw [horocycleMean,curveMean,cuspFamily_initial_constant_term N hN g h s hs,
    continuedEntry_initial N hN g h s hs]

/-- Every member of the native continuous family used in the actual
four-spectrum packet now has the physical two-cusp constant row. -/
theorem critical_native_constant_term (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (t y : ℝ) (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, cuspFamily N (nativeFrameOrbit N g) (criticalPoint t)
      (normalizedScaling N hN h • horizontalPoint y hy x)) =
      incoming N g h (criticalPoint t) y + continuedEntry N hN g h (criticalPoint t)*
        (y : ℂ)^(1-criticalPoint t) := by
  apply actual_constant_term N hN g h
  · norm_num [criticalPoint,Complex.mul_re]
  · intro he
    have H := congrArg Complex.re he
    norm_num [criticalPoint,Complex.mul_re] at H

end
end ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110
