import ImbalancedChen.Part3ActualCompletedPrincipalMeromorphic
import ImbalancedChen.Part3ActualInitialPrincipalAutomorphy
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected

/-! The actual principal modular identity on the pole-excluded complex
plane from the original completed initial formula on the real ray. -/

namespace ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a

noncomputable section
open Set Filter
open scoped Topology UpperHalfPlane MatrixGroups
open PrimitiveEisensteinParameterAnalytic PrimitiveEisensteinParameterAutomorphy

/-- The original completed initial formula is only needed arbitrarily
near 2 on one side of the real axis, for each physical spatial point. -/
def PrincipalInitialRealRay : Prop :=
  ∀ z : ℍ, ∀ᶠ r : ℝ in 𝓝[Set.Ioi (2 : ℝ)] (2 : ℝ),
    completedActualEisenstein (r : ℂ) z =
      ((Real.pi : ℂ) ^ (-(r : ℂ)) * Complex.Gamma (r : ℂ) * riemannZeta (2 * (r : ℂ))) *
        primitiveComplexEisenstein (r : ℂ) z

private theorem poleExcluded_isPreconnected : IsPreconnected (({0, 1} : Set ℂ)ᶜ) := by
  have hc : ({0, 1} : Set ℂ).Countable := ((Set.finite_singleton (1 : ℂ)).insert 0).countable
  have hr : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  exact (Set.Countable.isConnected_compl_of_one_lt_rank hr hc).isPreconnected

theorem completedActualEisenstein_SL2_invariant_of_initial_real
    (hinit : PrincipalInitialRealRay) (s : ℂ) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (γ : SL(2, ℤ)) (z : ℍ) :
    completedActualEisenstein s (γ • z) = completedActualEisenstein s z := by
  have ht : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[Ioi (2 : ℝ)] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    have hc : ContinuousWithinAt (Complex.ofReal : ℝ → ℂ) (Ioi (2 : ℝ)) 2 :=
      Complex.continuous_ofReal.continuousWithinAt
    have hmaps : MapsTo (Complex.ofReal : ℝ → ℂ) (Ioi (2 : ℝ)) ({(2 : ℂ)} : Set ℂ)ᶜ := by
      intro r hr
      have hne : r ≠ (2 : ℝ) := (mem_Ioi.mp hr).ne'
      have hC : (r : ℂ) ≠ 2 := by exact_mod_cast hne
      simpa only [mem_compl_iff, mem_singleton_iff] using hC
    simpa only [Complex.ofReal_ofNat] using hc.tendsto_nhdsWithin hmaps
  have hr : ∀ᶠ r : ℝ in 𝓝[Ioi (2 : ℝ)] (2 : ℝ), 1 < r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (by norm_num : (1 : ℝ) < 2).trans (mem_Ioi.mp hr)
  have he : ∀ᶠ r : ℝ in 𝓝[Ioi (2 : ℝ)] (2 : ℝ),
      completedActualEisenstein (r : ℂ) (γ • z) = completedActualEisenstein (r : ℂ) z := by
    filter_upwards [hinit (γ • z), hinit z, hr] with r hu hv hr
    rw [hu, hv, primitiveComplexEisenstein_SL2_invariant _ (by simpa only [Complex.ofReal_re] using hr) γ z]
  have hfrequent : ∃ᶠ w : ℂ in 𝓝[≠] (2 : ℂ),
      completedActualEisenstein w (γ • z) = completedActualEisenstein w z :=
    ht.frequently he.frequently
  have htwo : (2 : ℂ) ∈ ({0, 1} : Set ℂ)ᶜ := by norm_num
  exact ((completedActualEisenstein_analyticOnNhd (γ • z)).eqOn_of_preconnected_of_frequently_eq
    (completedActualEisenstein_analyticOnNhd z) poleExcluded_isPreconnected htwo hfrequent)
      (by simpa using And.intro hs₀ hs₁)

end
end ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a

namespace ImbalancedChen.Part3.PrimeLevelEisensteinDegeneracy20261025a

open scoped UpperHalfPlane

/-- Positive real dilation of the native upper half plane. -/
def dilate (a : ℝ) (ha : 0 < a) (z : ℍ) : ℍ :=
  ⟨(a : ℂ) * (z : ℂ), by simpa using mul_pos ha z.im_pos⟩

end ImbalancedChen.Part3.PrimeLevelEisensteinDegeneracy20261025a

namespace ImbalancedChen.Part3.FiniteLevelEisensteinOldforms20261025a

open scoped UpperHalfPlane
open PrimeLevelEisensteinDegeneracy20261025a

def pnatDilate (n : ℕ+) (z : ℍ) : ℍ :=
  dilate (n : ℝ) (by exact_mod_cast n.pos) z

end ImbalancedChen.Part3.FiniteLevelEisensteinOldforms20261025a

namespace ImbalancedChen.Part3.ActualPrincipalOldformRemoval20261102r

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Gamma0DegeneracyMapSourceOnly CompletedActualEisensteinIdentity20261025a
open FiniteLevelEisensteinOldforms20261025a PrimeLevelEisensteinDegeneracy20261025a

theorem pnatDilate_eq_degeneracy (d : ℕ+) (w : ℍ) :
    pnatDilate d w = degeneracyDiagonal d d.pos • w := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast d.pos
  have hs : (Real.sqrt (d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne'
  have sq : (Real.sqrt (d : ℝ) : ℂ)^2 = (d : ℂ) := by exact_mod_cast Real.sq_sqrt hd.le
  symm
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [degeneracyDiagonal, pnatDilate, dilate, div_eq_mul_inv, mul_assoc]
  field_simp [hs]
  linear_combination (w : ℂ) * sq

theorem principal_dilation_Gamma0_invariant_of_initial_real (hinit : PrincipalInitialRealRay)
    (N : ℕ) (hN : 0 < N) (d : ℕ+) (hd : (d : ℕ) ∣ N)
    (s : ℂ) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (w : ℍ) :
    completedActualEisenstein s (pnatDilate d (γ • w)) =
      completedActualEisenstein s (pnatDilate d w) := by
  have hNd : 0 < N / (d : ℕ) := Nat.div_pos (Nat.le_of_dvd hN hd) d.pos
  have hmul : N / (d : ℕ) * (d : ℕ) = N := Nat.div_mul_cancel hd
  have H := scaled_function_gamma0_invariant (N / (d : ℕ)) d hNd d.pos
    (completedActualEisenstein s)
    (fun g _ z => completedActualEisenstein_SL2_invariant_of_initial_real hinit s hs₀ hs₁ g z)
    γ (by simpa only [hmul] using hγ) w
  simpa only [pnatDilate_eq_degeneracy] using H

end
end ImbalancedChen.Part3.ActualPrincipalOldformRemoval20261102r

namespace ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open ActualCriticalCuspEvaluation20261110 ActualYoungCriticalD20261110
open CompletedActualEisensteinIdentity20261025a ActualPrincipalOldformRemoval20261102r

theorem principalIncoming_Gamma0_invariant_of_initial_real (hinit : PrincipalInitialRealRay)
    (N : ℕ) (hN : 0 < N) (d : ℕ+) (hd : (d : ℕ) ∣ N) (t : ℝ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    incoming (1 : DirichletCharacter ℂ 1) d t (γ • z) =
      incoming (1 : DirichletCharacter ℂ 1) d t z := by
  have hre : (criticalPoint t).re = 1 / 2 := by norm_num [criticalPoint, Complex.mul_re]
  have h0 : criticalPoint t ≠ 0 := by
    intro H
    rw [H] at hre
    norm_num at hre
  have h1 : criticalPoint t ≠ 1 := by
    intro H
    rw [H] at hre
    norm_num at hre
  have H := principal_dilation_Gamma0_invariant_of_initial_real hinit N hN d hd
    (criticalPoint t) h0 h1 γ hγ z
  have hOrd (w : ℍ) :
      ordinary (1 : DirichletCharacter ℂ 1) (criticalPoint t) w = principalOrdinary (criticalPoint t) w := by
    unfold ordinary
    exact if_pos rfl
  unfold incoming
  rw [hOrd, hOrd]
  unfold principalOrdinary
  rw [← pnatDilate_eq_degeneracy, ← pnatDilate_eq_degeneracy, H]

end
end ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110
