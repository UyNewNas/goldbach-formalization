import ImbalancedChen.Part3ActualPrincipalCompletionScale
import ImbalancedChen.Part3PrincipalRealLatticeFourierZeta
import ImbalancedChen.Part3PrincipalRealLatticeGcd
import ImbalancedChen.Part3ActualPrincipalCriticalIdentity

/-! The original completed primitive Eisenstein identity, first on the
real initial line by actual pointwise Fourier reconstruction, then on
Re(s)>1 by analytic uniqueness. -/
namespace ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a
noncomputable section
open Set Filter Complex
open scoped Topology UpperHalfPlane MatrixGroups
open CompletedEisensteinReflection20261025a
open PrimitiveEisensteinParameterAnalytic RealEisensteinSeedConvergence
open PrincipalRealPositiveC20261202 PrincipalRealLatticeFourier20261202
open PrincipalRealLatticeGcd20261202

/-- Both sides are reconstructed on the original horizontal circle, using
its genuine full integer Fourier coefficients and convergence. -/
theorem completedFourier_eq_completion_of_primitive_real
    (y : ℝ) (hy : 0 < y) (r : ℝ) (hr : 1 < r) (x : ℝ) :
    completedEisensteinFourier (r : ℂ) y x =
      completionFactor (r : ℂ) * primitiveComplexEisenstein (r : ℂ) (horizontalPoint y hy x) := by
  let g : ℂ := (Real.pi : ℂ) ^ (-(r : ℂ)) * Complex.Gamma (r : ℂ) / 2
  let F : C(UnitAddCircle, ℂ) := g • realLatticeTraceCircle r hr y hy
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hs : 1 < (r : ℂ).re := by simpa only [Complex.ofReal_re] using hr
  have hcoeff : fourierCoeff F = completedPrincipalCoefficient (r : ℂ) y := by
    funext n
    change fourierCoeff (fun a => g * realLatticeTraceCircle r hr y hy a) n = _
    rw [fourierCoeff.const_mul, realLatticeTraceCircle_fourierCoeff r hr y hy n]
    by_cases hn : n = 0
    · subst n
      rw [realLatticeScalarFourier_zero r hr y hy]
      exact scaled_real_lattice_constant hs y
    · rw [realLatticeScalarFourier_nonzero r hr y hy n hn]
      exact scaled_real_lattice_nonzero hs y n hn
  have hsum : Summable (fourierCoeff F) := by
    rw [hcoeff]
    exact (completedPrincipalCoefficient_norm_summable (r : ℂ) hy).of_norm
  have H := has_pointwise_sum_fourier_series_of_summable hsum (x : UnitAddCircle)
  calc
    _ = ∑' n : ℤ, completedPrincipalCoefficient (r : ℂ) y n * fourier n (x : UnitAddCircle) :=
      (completedPrincipalFourierSeries_eq (r : ℂ) hy x).symm
    _ = F (x : UnitAddCircle) := by
      simpa only [hcoeff, smul_eq_mul] using H.tsum_eq
    _ = _ := by
      change g * realLatticeTraceCircle r hr y hy (x : UnitAddCircle) = _
      rw [realLatticeTraceCircle_coe r hr y hy x]
      change g * ((∑' v : Fin 2 → ℤ, seed r (horizontalPoint y hy x) v : ℝ) : ℂ) = _
      rw [real_lattice_seed_tsum_eq_two_zeta_mul_primitive r hr]
      dsimp [g, completionFactor]
      ring

/-- The real initial value for every physical spatial point, with every
original completion factor. -/
theorem completedActualEisenstein_eq_initial_real (r : ℝ) (hr : 1 < r) (z : ℍ) :
    completedActualEisenstein (r : ℂ) z =
      completionFactor (r : ℂ) * primitiveComplexEisenstein (r : ℂ) z := by
  have hz : horizontalPoint z.im z.im_pos z.re = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> rfl
  simpa only [completedActualEisenstein, hz] using
    completedFourier_eq_completion_of_primitive_real z.im z.im_pos r hr z.re

/-- This supplies the precise real-ray input used by the already verified
principal modular continuation. -/
theorem principalInitialRealRay : PrincipalInitialRealRay := by
  intro z
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact completedActualEisenstein_eq_initial_real r
    ((by norm_num : (1 : ℝ) < 2).trans (mem_Ioi.mp hr)) z

theorem completedActualEisenstein_SL2_invariant (s : ℂ) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (γ : SL(2, ℤ)) (z : ℍ) :
    completedActualEisenstein s (γ • z) = completedActualEisenstein s z :=
  completedActualEisenstein_SL2_invariant_of_initial_real principalInitialRealRay s hs₀ hs₁ γ z

end
end ImbalancedChen.Part3.CompletedActualEisensteinIdentity20261025a

namespace ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open CompletedActualEisensteinIdentity20261025a

/-- The actual principal incoming mode descends at every real spectral
parameter and every originally occupied divisor. -/
theorem principalIncoming_Gamma0_invariant
    (N : ℕ) (hN : 0 < N) (d : ℕ+) (hd : (d : ℕ) ∣ N) (t : ℝ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    incoming (1 : DirichletCharacter ℂ 1) d t (γ • z) =
      incoming (1 : DirichletCharacter ℂ 1) d t z :=
  principalIncoming_Gamma0_invariant_of_initial_real principalInitialRealRay N hN d hd t γ hγ z

end
end ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110
