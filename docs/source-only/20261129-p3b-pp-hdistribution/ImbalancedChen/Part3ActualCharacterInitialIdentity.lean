import ImbalancedChen.Part3ActualCharacterCompletedFourier
import ImbalancedChen.Part3ActualCharacterCompletedFamilyEntire
import ImbalancedChen.Part3ActualNativeSpatialContinuity
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! Pointwise identification of the original signed completed nonprincipal
family on the actual horocycle, with the unchanged completion and L factors. -/
namespace ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110
noncomputable section
open Complex Set Filter MeasureTheory UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Topology
open ActualCharacterCompletedFourier20261110 ActualCharacterPoissonRows20261110
open ActualCharacterLatticeCompletion20261110 CharacterEisensteinSeries
open PrincipalRealPositiveC20261202

private theorem completedPrimitive_eq_lattice {q : ℕ} [NeZero q] (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    completedPrimitive hq χ s z =
      ((q : ℂ)^s / (Real.pi : ℂ)^s * Complex.Gamma s / gauss χ) * latticeG hq χ s z := by
  rw [latticeG_eq_LFunction_mul hq χ z s hs]
  rfl

private def physicalCircle {q : ℕ} [NeZero q] (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) : C(UnitAddCircle, ℂ) := by
  let f := fun x : ℝ => completedPrimitive hq χ s (horizontalPoint y hy x)
  let C := (q : ℂ)^s / (Real.pi : ℂ)^s * Complex.Gamma s / gauss χ
  have hF (x : ℝ) : f x = C * latticeG hq χ s (horizontalPoint y hy x) :=
    completedPrimitive_eq_lattice hq χ s hs _
  have hP : Function.Periodic f 1 := by
    intro x
    rw [hF (x+1), hF x]
    exact congrArg (fun u : ℂ => C*u) (latticeG_horizontal_periodic hq χ s y hy x)
  have hC : Continuous f := by
    rw [show f = _ from funext hF]
    exact continuous_const.mul (latticeG_horizontal_continuous hq χ s hs y hy)
  exact ⟨hP.lift, by
    unfold Function.Periodic.lift
    exact hC.quotient_liftOn' _⟩

/-- Pointwise physical identification, with both signs and the original
zero mode evaluated on the same unit circle. -/
theorem completedFamily_initial {q : ℕ} [NeZero q] (hq : 0 < q) (h1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    completedFamily χ s z = completedPrimitive hq χ s z := by
  let F := physicalCircle hq χ s hs z.im z.im_pos
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hF (x : ℝ) : F (x : UnitAddCircle) = completedPrimitive hq χ s
      (horizontalPoint z.im z.im_pos x) := rfl
  have hC : fourierCoeff F = fun n => continuedCoefficient χ n z.im s := by
    funext n
    rw [fourierCoeff_eq_intervalIntegral _ n (0 : ℝ)]
    simp only [div_one,one_smul,zero_add,smul_eq_mul,PowerSeedPeriodization.native_fourier_phase,hF]
    exact physical_completed_coefficient hq h1 χ hχ s hs z.im z.im_pos n
  have hS : Summable (fourierCoeff F) := by
    rw [hC]
    exact (coefficient_norm_summable χ z.im z.im_pos s).of_norm
  have H := (has_pointwise_sum_fourier_series_of_summable (f := F) hS
    (z.re : UnitAddCircle)).tsum_eq
  have hz : horizontalPoint z.im z.im_pos z.re = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> rfl
  simpa only [completedFamily,hC,hF,hz,smul_eq_mul] using H

private theorem reciprocalL_eq_inv {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    {u : ℂ} (hu : u ≠ 1) (hre : 1 ≤ u.re) : reciprocalL η u = (η.LFunction u)⁻¹ := by
  by_cases hη : η = 1
  · subst η
    have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ q) (.inr hu) hre
    rw [reciprocalL,if_pos rfl,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hu]
    field_simp [sub_ne_zero.mpr hu,hL]
  · exact if_neg hη

/-- The original uncompleted nonprincipal family agrees with the literal
primitive character lattice throughout the defining complex half-plane. -/
theorem primitiveFamily_initial {q : ℕ} [NeZero q] (hq : 0 < q) (h1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    primitiveFamily χ s z = characterEisenstein hq χ s z := by
  have h2 : 1 < (2*s).re := by simp [Complex.mul_re]; linarith
  have hne : 2*s ≠ 1 := by intro h; simp [h] at h2
  rw [primitiveFamily,uncompletionFactor,completedFamily_initial hq h1 χ hχ s hs,completedPrimitive,
    reciprocalL_eq_inv _ hne h2.le]
  field_simp [Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hq.ne' : (q : ℂ) ≠ 0)),
    show (Real.pi : ℂ)^s ≠ 0 from Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
    Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re),gauss_ne_zero hχ,
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ^2) (.inr hne) h2.le]

end
end ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110

namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110
noncomputable section
open scoped UpperHalfPlane
open CharacterEisensteinSeries ActualCharacterCriticalFamily20261110
open ActualYoungCuspCoefficients20261110 ActualYoungDilationInverse20261110
open OriginalCharacterPairDilation20261102s Gamma0DegeneracyMapSourceOnly

theorem ordinary_initial {q : ℕ} [NeZero q] (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    ordinary χ s z = characterEisenstein hq χ s z := by
  by_cases h : q = 1
  · subst q
    exact ordinary_initial_conductor_one χ s hs z
  · simpa only [ordinary,if_neg h] using primitiveFamily_initial hq h χ hχ s hs z

theorem criticalD_initial {q L : ℕ} [NeZero q] (hq : 0 < q) (hL : 0 < L)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re)
    (j : ActualYoungDilationInverse20261110.Div L) (z : ℍ) :
    letI : NeZero (q^2*L) := ⟨mul_ne_zero (pow_ne_zero _ hq.ne') hL.ne'⟩
    criticalD χ hL j s z = D χ (lifted hq hL j) s z := by
  have hV : (fun b : ActualYoungDilationInverse20261110.Div L =>
      ordinary χ s (degeneracyDiagonal (dilation hL b) (dilation hL b).pos • z)) =
      (fun b => characterLatticeOldform hq χ (dilation hL b) s z) := by
    funext b
    exact ordinary_initial hq χ hχ s hs _
  unfold criticalD
  rw [hV]
  exact original_D_eq_oldform_cramer hq hL χ s hs j z

end
end ImbalancedChen.Part3.ActualYoungCriticalD20261110
