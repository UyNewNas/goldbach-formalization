import ImbalancedChen.Part3ActualCharacterInitialIdentity
import ImbalancedChen.Part3ActualCharacterInitialOldform

/-! Automorphy of the original completed signed family comes from its
initial lattice identity and its entire dependence on the parameter. -/
namespace ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110

noncomputable section
open Complex Set Filter UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Topology
open ActualCharacterCompletedFourier20261110 ActualCharacterPoissonRows20261110
open OriginalCharacterPairDilation20261102s Gamma0DegeneracyMapSourceOnly

theorem completed_oldform_invariant {q : ℕ} [NeZero q] (hq : 0 < q) (h1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (N : ℕ) (d : ℕ+)
    (hlevel : q^2*(d : ℕ) ∣ N) (g : SL(2,ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 N)
    (z : ℍ) (s : ℂ) :
    completedFamily χ s (degeneracyDiagonal d d.pos • (g • z)) =
      completedFamily χ s (degeneracyDiagonal d d.pos • z) := by
  let F : ℂ → ℂ := fun w => completedFamily χ w (degeneracyDiagonal d d.pos • (g • z))
  let G : ℂ → ℂ := fun w => completedFamily χ w (degeneracyDiagonal d d.pos • z)
  have heq : F =ᶠ[𝓝 (2 : ℂ)] G := by
    have hu : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hu] with w hw
    dsimp only [F, G]
    rw [completedFamily_initial hq h1 χ hχ w hw, completedFamily_initial hq h1 χ hχ w hw]
    unfold completedPrimitive
    exact congrArg (fun a : ℂ => ((q : ℂ)^w / (Real.pi : ℂ)^w * Complex.Gamma w / gauss χ) *
      ((χ^2).LFunction (2*w) * a))
      (characterLatticeOldform_invariant N hq χ d hlevel w hw g hg z)
  have hF : AnalyticOnNhd ℂ F univ :=
    (completedFamily_entire χ (degeneracyDiagonal d d.pos • (g • z))).differentiableOn.analyticOnNhd isOpen_univ
  have hG : AnalyticOnNhd ℂ G univ :=
    (completedFamily_entire χ (degeneracyDiagonal d d.pos • z)).differentiableOn.analyticOnNhd isOpen_univ
  exact congrFun (hF.eq_of_eventuallyEq hG heq) s

end
end ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110

namespace ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110

noncomputable section
open UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
open ActualCharacterCriticalFamily20261110 ActualCriticalCuspEvaluation20261110
open ActualYoungCriticalD20261110

theorem incoming_invariant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (N : ℕ) (hN : 0 < N) (d : ℕ+) (hle : q^2*(d : ℕ) ∣ N) (t : ℝ)
    (γ : SL(2,ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    incoming χ d t (γ • z) = incoming χ d t z := by
  by_cases h : q = 1
  · subst q
    have hd : (d : ℕ) ∣ N := by simpa only [one_pow, one_mul] using hle
    rw [χ.level_one]
    exact principalIncoming_Gamma0_invariant N hN d hd t γ hγ z
  · simpa only [incoming, ordinary, if_neg h, primitiveFamily] using
      congrArg (fun w : ℂ => uncompletionFactor χ (criticalPoint t) * w)
        (completed_oldform_invariant (NeZero.pos q) h χ hχ N d hle γ hγ z (criticalPoint t))

end
end ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110
