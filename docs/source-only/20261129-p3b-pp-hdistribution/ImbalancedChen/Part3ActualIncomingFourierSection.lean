import ImbalancedChen.Part3ActualFrickeCuspPhase
import ImbalancedChen.Part3ActualCriticalCuspEvaluation
import ImbalancedChen.Part3PrincipalRealPositiveC

namespace ImbalancedChen.Part3.ActualPrincipalCuspOneRemoval20261102r

/-- The exact signed scaling phase in the original cusp-one chart. -/
noncomputable def sourceCuspPhase (N : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))

end ImbalancedChen.Part3.ActualPrincipalCuspOneRemoval20261102r

/-! The original two observing-frame sections, with the same signed
Fourier phase and physical radial function. -/
namespace ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110

noncomputable section
open Complex Set Filter Topology UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualCriticalCuspEvaluation20261110 ActualFrickeCuspPhase20261025a
open ActualCuspFourierSectionSourceOnly ComplexOrderKBridgeSourceOnly
open FrickeNormalizer PowerSeedFourierLaplaceFubini ActualPrincipalCuspOneRemoval20261102r
open PrincipalRealPositiveC20261202 (horizontalPoint)

private theorem same_horizontal (y : ℝ) (hy : 0 < y) (x : ℝ) :
    horizontal y hy x = horizontalPoint y hy x := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [horizontal, horizontalPoint]

def sectionMode (N : ℕ) (hN : 0 < N) (one : Bool) (F : ℍ → ℂ)
    (n : ℤ) (y : ℝ) (hy : 0 < y) : ℂ :=
  if one then sourceCuspPhase N n*∫ x in (0 : ℝ)..1, fourierPhase n x*
    F (frickeSL N hN • horizontalPoint y hy x)
  else ∫ x in (0 : ℝ)..1, fourierPhase n x*F (horizontalPoint y hy x)

theorem sectionMode_cuspOne (N : ℕ) (hN : 0 < N) (F : ℍ → ℂ)
    (hF : ∀ g : SL(2,ℤ), g ∈ CongruenceSubgroup.Gamma0 N → ∀ z : ℍ,F (g • z) = F z)
    (n : ℤ) (y : ℝ) (hy : 0 < y) :
    sectionMode N hN true F n y hy = fourierCoeff (sigmaOneSection N hN F hF y hy) n := by
  rw [sigmaOne_fourierCoeff_fricke_phase,frickeFourierCoeff,fourierCoeff_eq_intervalIntegral _ n (0 : ℝ)]
  simp only [sectionMode,if_true,sourceCuspPhase,div_one,one_smul,zero_add,smul_eq_mul,
    PowerSeedPeriodization.native_fourier_phase]
  apply congrArg (fun c : ℂ => Complex.exp (2*Real.pi*Complex.I*(n : ℂ)/(N : ℂ))*c)
  apply intervalIntegral.integral_congr
  intro x _
  change _ = fourierPhase n x*F (frickeSL N hN • horizontal y hy x)
  rw [same_horizontal]

end
end ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110
