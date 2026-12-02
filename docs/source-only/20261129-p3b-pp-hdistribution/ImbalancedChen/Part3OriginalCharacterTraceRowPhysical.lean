import ImbalancedChen.Part3ActualCharacterOriginalCuspFourier
import ImbalancedChen.Part3ActualIncomingFourierSection

/-! The literal physical Whittaker coefficients, preserving both frame
phases and the original complementary dilation. -/
namespace ImbalancedChen.Part3.OriginalCharacterTraceRow20261110

noncomputable section
open Complex Set MeasureTheory
open scoped BigOperators UpperHalfPlane MatrixGroups
open ActualCharacterCriticalFamily20261110 ActualCharacterOriginalCuspFourier20261110
open ActualFrickeCuspPhase20261025a ComplexOrderKBridgeSourceOnly ActualPrincipalCuspOneRemoval20261102r
open PowerSeedFourierLaplaceFubini
open PrincipalRealPositiveC20261202 (horizontalPoint)

/-- R=sqrt(|n|)*rho_W is half the actual sqrt(y)K coefficient. The second
oldform index e below is the complementary positive dilation N/(q²d). -/
def cuspOneR {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ)
    (e : ℕ+) (n : ℤ) (s : ℂ) : ℂ :=
  sourceCuspPhase N n * (χ (-1 : ZMod q) * (infinityK χ e n s / 2))

theorem physical_infinity_whittaker {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (d : ℕ+) (s : ℂ) (y : ℝ) (hy : 0 < y) (n : ℤ) (hn : n ≠ 0) :
    (∫ x in (0 : ℝ)..1, fourierPhase n x * oldform χ d s (horizontalPoint y hy x)) =
      ((infinityK χ d n s/2) / (Real.sqrt |(n : ℝ)| : ℂ)) *
        (2*(Real.sqrt (|(n : ℝ)| * y) : ℂ)) * complexOrderK (s-1/2) (2*Real.pi*|(n : ℝ)| * y) := by
  have hr : (Real.sqrt |(n : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast hn))).ne'
  rw [infinity_fourier χ d s y hy n hn,Real.sqrt_mul (abs_nonneg _),Complex.ofReal_mul]
  field_simp [hr]

theorem physical_whittaker {q : ℕ} [NeZero q] (hq : 0 < q) (h1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (N : ℕ) (hN : 0 < N)
    (d : ℕ+) (hlevel : q^2*(d : ℕ) ∣ N) (s : ℂ) (y : ℝ) (hy : 0 < y)
    (n : ℤ) (hn : n ≠ 0) :
    fourierCoeff (sigmaOneSection N hN (oldform χ d s)
      (oldform_invariant hq h1 χ hχ N d hlevel s) y hy) n =
      (cuspOneR χ N (complement N q hN hq d hlevel) n s / (Real.sqrt |(n : ℝ)| : ℂ)) *
        (2*(Real.sqrt (|(n : ℝ)| * y) : ℂ)) * complexOrderK (s-1/2) (2*Real.pi*|(n : ℝ)| * y) := by
  have hr : (Real.sqrt |(n : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast hn))).ne'
  rw [original_cuspOne_fourier hq h1 χ hχ N hN d hlevel s y hy n hn,cuspOneR,
    sourceCuspPhase,Real.sqrt_mul (abs_nonneg _),Complex.ofReal_mul]
  field_simp [hr]

end
end ImbalancedChen.Part3.OriginalCharacterTraceRow20261110
