import ImbalancedChen.Part3ActualCharacterAllRowsFourier
import ImbalancedChen.Part3ActualCharacterLatticeCompletion
import ImbalancedChen.Part3ActualCharacterSpatialContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Young (4.1)–(4.3) at infinity for every nontrivial primitive conductor
in the trivial-nebentypus class. Absolute integration starts on the
original horizontal segment of the genuine primitive lattice function.
The finite divisor expression continues each signed Fourier coefficient.
-/
namespace ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110

noncomputable section
open Complex Set MeasureTheory UpperHalfPlane EisensteinSeries Filter
open scoped UpperHalfPlane BigOperators
open ActualCharacterLatticeCompletion20261110 ActualCharacterPoissonRows20261110
open RealEisensteinSeedConvergence CharacterEisensteinSeries CharacterEisensteinRowAction
open PrincipalRealPositiveC20261202 PowerSeedFourierLaplaceFubini
open NativeCuspComplexPowerFourier20261027 ComplexOrderKBridgeSourceOnly
open ComplexOrderKEntire20261025a

theorem latticeFourier_zero {q : ℕ} [NeZero q] (hq : 0 < q) (h1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) : latticeFourier hq χ s y hy 0 = 0 := by
  rw [latticeFourier_nat_c hq h1 χ s hs]
  suffices hzero : (fun c : ℕ => blockFourier hq χ c s y hy 0) = 0 by
    rw [hzero]
    exact tsum_zero
  funext c
  by_cases hc : c = 0
  · subst c
    simpa using block_zero hq h1 χ s y hy 0
  · let : NeZero c := ⟨hc⟩
    rw [positive_blockFourier c q hq χ hχ s hs]
    simp [χ.map_zero' h1]

theorem latticeFourier_divisor {q : ℕ} [NeZero q] (hq : 0 < q) (h1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) (n : ℤ) (hn : n ≠ 0) :
    latticeFourier hq χ s y hy n =
      (q : ℂ)^(-s) * gauss χ * weightedDivisor χ n s * nonzeroKExpression y n s := by
  rw [latticeFourier_nat_c hq h1 χ s hs]
  calc
    _ = ∑ c ∈ n.natAbs.divisors, blockFourier hq χ c s y hy n := by
      apply tsum_eq_sum
      intro c hc
      by_cases hc0 : c = 0
      · subst c
        simpa using block_zero hq h1 χ s y hy n
      · let : NeZero c := ⟨hc0⟩
        have hnd : ¬ (c : ℤ) ∣ n := fun h => hc
          (Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp h,Int.natAbs_ne_zero.mpr hn⟩)
        rw [positive_blockFourier c q hq χ hχ s hs,if_neg hnd]
    _ = _ := by
      unfold weightedDivisor
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c hc
      have hc0 := (Nat.pos_of_mem_divisors hc).ne'
      let : NeZero c := ⟨hc0⟩
      have hd := Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hc : c ∣ n.natAbs)
      rw [positive_blockFourier c q hq χ hχ s hs,if_pos hd,actualPowerFourier_nonzero hy hn s hs,
        rowScale,sub_eq_add_neg (1 : ℂ) (2 * s), Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hc0),
        Complex.cpow_one]
      ring

def completedPrimitive {q : ℕ} [NeZero q] (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    (s : ℂ) (z : ℍ) : ℂ :=
  ((q : ℂ)^s / (Real.pi : ℂ)^s * Complex.Gamma s / gauss χ) *
    ((χ^2).LFunction (2 * s) * characterEisenstein hq χ s z)

/-- The Fourier integral of Young's actual E* in its defining domain. The
conjugated second character is evaluated at the signed quotient n/c. -/
theorem physical_completed_coefficient {q : ℕ} [NeZero q] (hq : 0 < q) (h1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) (n : ℤ) :
    (∫ x in (0 : ℝ)..1, fourierPhase n x *
      completedPrimitive hq χ s (horizontalPoint y hy x)) = continuedCoefficient χ n y s := by
  let C := (q : ℂ)^s / (Real.pi : ℂ)^s * Complex.Gamma s / gauss χ
  have hfactor (x : ℝ) : fourierPhase n x * completedPrimitive hq χ s (horizontalPoint y hy x) =
      C * (fourierPhase n x * latticeG hq χ s (horizontalPoint y hy x)) := by
    rw [completedPrimitive,latticeG_eq_LFunction_mul hq χ _ _ hs]
    dsimp only [C]
    ring
  simp_rw [hfactor]
  rw [intervalIntegral.integral_const_mul]
  change C * latticeFourier hq χ s y hy n = _
  by_cases hn : n = 0
  · subst n
    rw [latticeFourier_zero hq h1 χ hχ s hs]
    simp [continuedCoefficient]
  · have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hpC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [latticeFourier_divisor hq h1 χ hχ s hs y hy n hn,continuedCoefficient,if_neg hn,
      nonzeroKExpression,amplitude,Complex.cpow_neg]
    dsimp only [C]
    field_simp [show (q : ℂ)^s ≠ 0 from Complex.cpow_ne_zero_iff.mpr (.inl hqC),
      show (Real.pi : ℂ)^s ≠ 0 from Complex.cpow_ne_zero_iff.mpr (.inl hpC),
      Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re),gauss_ne_zero hχ]

end
end ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110
