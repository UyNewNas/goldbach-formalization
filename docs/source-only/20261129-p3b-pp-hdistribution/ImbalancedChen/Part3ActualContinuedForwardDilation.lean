import ImbalancedChen.Part3ActualCriticalScatteringNativeReflection
import ImbalancedChen.Part3ActualCharacterInitialIdentity

/-! The original forward character expansion in the actual continued
native parabolic columns. -/
namespace ImbalancedChen.Part3.ActualReflectedCuspSpans20261110

noncomputable section
open Set Filter Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualCriticalScatteringReciprocity20261110 ActualCriticalCuspEvaluation20261110
open ActualCharacterCuspExpansion20261110 ActualYoungCriticalCusps20261110
open ActualCharacterCriticalFamily20261110 ActualYoungCriticalD20261110
open ActualCharacterCuspRowReduction20261110 OriginalCharacterPairDilation20261102s
open Gamma0DegeneracyMapSourceOnly

theorem continued_forward_dilation {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (B : ℕ+) (N : ℕ) [NeZero N] (hle : q^2*(B : ℕ) ∣ N)
    (s : ℂ) (hs : 1/2 ≤ s.re) (h1 : s ≠ 1) (z : ℍ) :
    ordinary χ s (degeneracyDiagonal B B.pos • z) =
      ∑ a : CuspRowClass N, cuspCoefficient (NeZero.pos q) χ B N (classFrame a) s *
        cuspFamily N (nativeCuspEquiv N a) s z := by
  classical
  let C := fun a : CuspRowClass N => cuspCoefficient (NeZero.pos q) χ B N (classFrame a)
  let F := fun a : CuspRowClass N => fun w : ℂ => cuspFamily N (nativeCuspEquiv N a) w z
  have hc (a) : Differentiable ℂ (C a) := by
    unfold C cuspCoefficient rowWeight
    fun_prop
  have hf (a : CuspRowClass N) := cuspFamily_meromorphic N (nativeCuspEquiv N a) z
  have H : Meromorphic (fun w => ∑ a : CuspRowClass N, C a w*F a w) := by
    apply Meromorphic.fun_sum
    intro a _
    have hc' : Meromorphic (C a) := fun w =>
      ((analyticOnNhd_univ_iff_differentiable.mpr (hc a)) w (mem_univ _)).meromorphicAt
    exact hc'.fun_mul (hf a)
  have hD (a) : DifferentiableAt ℂ (F a) s := parameterFamily_differentiable _ z s hs h1
  apply eq_at_regular_of_initial (fun w _ => ordinary_meromorphic χ _ w) (fun w _ => H w) _
    (fun he => by norm_num [he] at hs) h1 (ordinary_differentiable χ _ s hs h1).continuousAt
    (DifferentiableAt.fun_sum (fun a _ => ((hc a) s).mul (hD a))).continuousAt
  intro w hw
  rw [ordinary_initial (NeZero.pos q) χ hχ w hw]
  change characterLatticeOldform (NeZero.pos q) χ B w z = _
  simp only [F,C,show ∀ a : CuspRowClass N, nativeCuspEquiv N a = nativeFrameOrbit N (classFrame a)
    from fun _ => rfl,cuspFamily_initial N _ w hw]
  exact actual_oldform_eq_finite_cusp_sum (NeZero.pos q) χ B N hle w hw z

end
end ImbalancedChen.Part3.ActualReflectedCuspSpans20261110
