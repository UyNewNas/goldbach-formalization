import ImbalancedChen.Part3ActualPrincipalFourierEntire
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The literal completed principal Fourier expression is meromorphic,
with analyticity on the complement of its two poles, including the
original derivative value at the center. -/

noncomputable section
open Filter Set
open scoped Topology UpperHalfPlane
open ImbalancedChen.Part3.CompletedEisensteinReflection20261025a
open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence

namespace ImbalancedChen.Part3.CompletedEisensteinMeromorphic20261025a

theorem heightPower_differentiable {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) := by
  exact differentiable_id.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))

theorem reflectedHeightPower_differentiable {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ (1 - s)) := by
  exact (differentiable_id.const_sub (1 : ℂ)).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))

theorem heightDifference_entire {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (heightDifference y) := by
  exact (heightPower_differentiable hy).sub (reflectedHeightPower_differentiable hy)

/-- The middle point uses the derivative value of dslope, not totalized division. -/
theorem reflectionHeightQuotient_entire {y : ℝ} (hy : 0 < y) :
    Differentiable ℂ (reflectionHeightQuotient y) := by
  have hd : Differentiable ℂ (dslope (heightDifference y) (1 / 2 : ℂ)) := by
    exact differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (s := (univ : Set ℂ))
        (c := (1 / 2 : ℂ)) Filter.univ_mem).mpr
          (heightDifference_entire hy).differentiableOn)
  exact hd.const_mul (1 / 2 : ℂ)

/-- All transcendental terms, with both rational polar terms omitted. -/
def completedFourierEntirePart (y x : ℝ) (s : ℂ) : ℂ :=
  completedRiemannZeta₀ (2 * s) * (y : ℂ) ^ s +
    completedRiemannZeta₀ (2 * s - 1) * (y : ℂ) ^ (1 - s) +
    reflectionHeightQuotient y s +
    2 * (Real.sqrt y : ℂ) * ∑' n, nonzeroFrequencyPair n s y x

theorem completedFourierEntirePart_differentiable {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Differentiable ℂ (completedFourierEntirePart y x) := by
  have hZ₁ : Differentiable ℂ (fun s : ℂ => completedRiemannZeta₀ (2 * s)) :=
    differentiable_completedZeta₀.comp (differentiable_id.const_mul 2)
  have hZ₂ : Differentiable ℂ (fun s : ℂ => completedRiemannZeta₀ (2 * s - 1)) :=
    differentiable_completedZeta₀.comp ((differentiable_id.const_mul 2).sub_const 1)
  exact (((hZ₁.mul (heightPower_differentiable hy)).add
    (hZ₂.mul (reflectedHeightPower_differentiable hy))).add
      (reflectionHeightQuotient_entire hy)).add
        ((nonzeroFrequencyPair_sum_differentiable hy x).const_mul _)

theorem completedEisensteinFourier_polar_decomposition (s : ℂ) (y x : ℝ) :
    completedEisensteinFourier s y x = completedFourierEntirePart y x s -
      (y : ℂ) ^ s / (2 * s) - (y : ℂ) ^ (1 - s) / (2 * (1 - s)) := by
  unfold completedEisensteinFourier completedConstant completedFourierEntirePart
  ring

private theorem completedEisensteinFourier_polar_function (y x : ℝ) :
    (fun s : ℂ => completedEisensteinFourier s y x) =
      completedFourierEntirePart y x -
        (fun s : ℂ => (y : ℂ) ^ s) / (fun s : ℂ => 2 * s) -
        (fun s : ℂ => (y : ℂ) ^ (1 - s)) / (fun s : ℂ => 2 * (1 - s)) := by
  funext s
  exact completedEisensteinFourier_polar_decomposition s y x

/-- Global meromorphy, including the actual removable value at s=1/2. -/
theorem completedEisensteinFourier_meromorphic {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Meromorphic (fun s : ℂ => completedEisensteinFourier s y x) := by
  intro s
  have hE := ((completedFourierEntirePart_differentiable hy x).analyticAt s).meromorphicAt
  have hA := ((heightPower_differentiable hy).analyticAt s).meromorphicAt
  have hB := ((reflectedHeightPower_differentiable hy).analyticAt s).meromorphicAt
  have hD₀ : MeromorphicAt (fun z : ℂ => 2 * z) s :=
    ((differentiable_id.const_mul (2 : ℂ)).analyticAt s).meromorphicAt
  have hD₁ : MeromorphicAt (fun z : ℂ => 2 * (1 - z)) s :=
    (((differentiable_id.const_sub (1 : ℂ)).const_mul (2 : ℂ)).analyticAt s).meromorphicAt
  rw [completedEisensteinFourier_polar_function]
  exact (hE.sub (hA.div hD₀)).sub (hB.div hD₁)

/-- No possible poles outside {0,1}; in particular s=1/2 is analytic. -/
theorem completedEisensteinFourier_analyticAt {y : ℝ} (hy : 0 < y) (x : ℝ)
    {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    AnalyticAt ℂ (fun z : ℂ => completedEisensteinFourier z y x) s := by
  have hD₀ : AnalyticAt ℂ (fun z : ℂ => 2 * z) s :=
    (differentiable_id.const_mul (2 : ℂ)).analyticAt s
  have hD₁ : AnalyticAt ℂ (fun z : ℂ => 2 * (1 - z)) s :=
    ((differentiable_id.const_sub (1 : ℂ)).const_mul (2 : ℂ)).analyticAt s
  have hn₀ : 2 * s ≠ 0 := mul_ne_zero (by norm_num) hs₀
  have hn₁ : 2 * (1 - s) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs₁.symm)
  rw [completedEisensteinFourier_polar_function]
  exact (((completedFourierEntirePart_differentiable hy x).analyticAt s).sub
      (((heightPower_differentiable hy).analyticAt s).div hD₀ hn₀)).sub
        (((reflectedHeightPower_differentiable hy).analyticAt s).div hD₁ hn₁)

theorem completedEisensteinFourier_analyticOnNhd {y : ℝ} (hy : 0 < y) (x : ℝ) :
    AnalyticOnNhd ℂ (fun s : ℂ => completedEisensteinFourier s y x)
      {s | s ≠ 0 ∧ s ≠ 1} := by
  intro s hs
  exact completedEisensteinFourier_analyticAt hy x hs.1 hs.2

end ImbalancedChen.Part3.CompletedEisensteinMeromorphic20261025a

namespace ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a

open CompletedEisensteinMeromorphic20261025a

theorem completedActualEisenstein_meromorphic (z : UpperHalfPlane) :
    Meromorphic (fun s => completedActualEisenstein s z) :=
  completedEisensteinFourier_meromorphic z.im_pos z.re

theorem completedActualEisenstein_analyticOnNhd (z : UpperHalfPlane) :
    AnalyticOnNhd ℂ (fun s => completedActualEisenstein s z) ({0, 1} : Set ℂ)ᶜ := by
  intro s hs
  have hs' : s ≠ 0 ∧ s ≠ 1 := by simpa using hs
  exact completedEisensteinFourier_analyticAt z.im_pos z.re hs'.1 hs'.2

end ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a
end
