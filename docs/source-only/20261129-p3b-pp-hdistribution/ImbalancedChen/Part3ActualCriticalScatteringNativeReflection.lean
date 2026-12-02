import ImbalancedChen.Part3ActualCriticalCuspEvaluation
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The original T08 reflection argument for the actual native cusp
family. The two omitted parameters in meromorphic uniqueness are 0 and 1. -/
namespace ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110

noncomputable section
open Set Filter Topology Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane ComplexConjugate
open ActualCharacterCuspExpansion20261110 ActualYoungCriticalCusps20261110
open NativeAllCuspEisenstein20261026b ActualCriticalCuspEvaluation20261110
open PrimitiveEisensteinParameterAnalytic

/-- The meromorphic uniqueness step used for the physical reciprocal
entries and the forward original character expansion. -/
theorem eq_at_regular_of_initial {f g : ℂ → ℂ} (hf : MeromorphicOn f ({0,1} : Set ℂ)ᶜ)
    (hg : MeromorphicOn g ({0,1} : Set ℂ)ᶜ) (hu : ∀ w : ℂ, 1 < w.re → f w = g w)
    {s : ℂ} (hs : s ≠ 0) (hs1 : s ≠ 1) (hfc : ContinuousAt f s) (hgc : ContinuousAt g s) :
    f s = g s := by
  let U := ({0,1} : Set ℂ)ᶜ
  let F := fun w => f w - g w
  have HM : MeromorphicOn F U := hf.fun_sub hg
  have hcount : ({0, 1} : Set ℂ).Countable :=
    ((Set.finite_singleton (1 : ℂ)).insert 0).countable
  have HU : IsPreconnected U :=
    (hcount.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have h₂ : (2 : ℂ) ∈ U := by norm_num [U]
  have hS : s ∈ U := by simpa [U] using And.intro hs hs1
  have ho : meromorphicOrderAt F 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hhalf : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hhalf] with w hw using sub_eq_zero.mpr (hu w hw)
  have hord : meromorphicOrderAt F s = ⊤ := by
    by_contra h
    exact (HM.meromorphicOrderAt_ne_top_of_isPreconnected HU hS h₂ h) ho
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique_of_eventuallyEq ((hfc.sub hgc).tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds (meromorphicOrderAt_eq_top_iff.mp hord)

private theorem reflected_meromorphic {F : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt F (conj a)) :
    MeromorphicAt (fun z => conj (F (conj z))) a := by
  obtain ⟨n,H⟩ := hf
  let B := fun z => (z-conj a)^n • F z
  have hB : ∀ᶠ w in 𝓝 (conj a), DifferentiableAt ℂ B w :=
    Complex.analyticAt_iff_eventually_differentiableAt.mp H
  have J : AnalyticAt ℂ (fun z => conj (B (conj z))) a := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.continuous_conj.continuousAt.preimage_mem_nhds hB] with z hz
    change DifferentiableAt ℂ ((conj : ℂ → ℂ) ∘ B ∘ (conj : ℂ → ℂ)) z
    exact differentiableAt_conj_conj_iff.mpr hz
  refine ⟨n,?_⟩
  simpa only [B,smul_eq_mul,map_mul,map_pow,map_sub,Complex.conj_conj] using J

private theorem original_seed_conjugation (N : ℕ) (g : SL(2, ℤ)) (s : ℂ) (z : ℍ) :
    cuspEisenstein N g (conj s) z = conj (cuspEisenstein N g s z) := by
  have hw : widthFactor N g (conj s) = conj (widthFactor N g s) := by
    rw [widthFactor, widthFactor, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
  have hs (v : PrimitivePair) : complexSeed z v (conj s) = conj (complexSeed z v s) := by
    rw [complexSeed, complexSeed, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  have ht : conj (∑' v : AllowedPair N g, complexSeed z v.1 s) =
      ∑' v : AllowedPair N g, conj (complexSeed z v.1 s) := RCLike.conjCLE.map_tsum
  simp only [cuspEisenstein, map_mul, map_div₀, map_one, map_ofNat, hw, ht, hs]

/-- Native Schwarz reflection for each genuine continued parabolic cusp
function at physical z. In particular conjugation at t reverses t. -/
theorem original_cusp_conjugation (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (z : ℍ)
    (s : ℂ) (hs : 1/2 ≤ s.re) (hs1 : s ≠ 1) :
    cuspFamily N (nativeFrameOrbit N g) (conj s) z = conj (cuspFamily N (nativeFrameOrbit N g) s z) := by
  let F := fun w => cuspFamily N (nativeFrameOrbit N g) w z
  have HM := cuspFamily_meromorphic N (nativeFrameOrbit N g) z
  have H (w : ℂ) (hw : 1/2 ≤ w.re) (h1 : w ≠ 1) : DifferentiableAt ℂ F w :=
    parameterFamily_differentiable _ z w hw h1
  have hc1 : conj s ≠ 1 := by
    intro he
    apply hs1
    simpa only [Complex.conj_conj, map_one] using congrArg (fun w : ℂ => conj w) he
  have hs0 : s ≠ 0 := by
    intro he
    norm_num [he] at hs
  have hrev : ContinuousAt (fun w => conj (F (conj w))) s := by
    exact (Complex.continuous_conj.continuousAt.comp
      ((H (conj s) (by simpa using hs) hc1).continuousAt.comp Complex.continuous_conj.continuousAt))
  have E : F s = conj (F (conj s)) := by
    apply eq_at_regular_of_initial (fun w _ => HM w) (fun w _ => reflected_meromorphic (HM (conj w))) _
      hs0 hs1 (H s hs hs1).continuousAt hrev
    intro w hw
    have hwc : 1 < (conj w).re := by simpa using hw
    simp only [cuspFamily_initial N g w hw,cuspFamily_initial N g (conj w) hwc,
      original_seed_conjugation,Complex.conj_conj]
  simpa only [F,Complex.conj_conj] using (congrArg conj E).symm

end
end ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110
