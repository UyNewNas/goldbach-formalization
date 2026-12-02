import ImbalancedChen.Part3ActualContinuousClassFourier
import ImbalancedChen.Part3ActualPhysicalGeometricFourier
import Batteries.Tactic.OpenPrivate

/-! The recovered geometric continuation of the very same physical native
Fourier coefficients at infinity and cusp one. -/
namespace ImbalancedChen.Part3.GeometricCriticalEisenstein20261123

noncomputable section
open Complex Set Filter Topology Matrix MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualCharacterCuspExpansion20261110 ActualYoungCriticalCusps20261110
open ActualYoungFormalClass20261110 ActualCuspDenominatorClasses20261110
open ActualOrdinaryContinuousModes20261110 ActualContinuousClassFourier20261110
open ActualCriticalCuspEvaluation20261110 ActualFrickeCuspPhase20261025a ActualCuspFourierSectionSourceOnly
open Gamma0GeneralCuspWidth20261025a Gamma0GeneralCuspUnitPeriod20261025a Gamma0ActualCuspsSourceOnly
open NativeCuspComplexPowerFourier20261027 PowerSeedFourierLaplaceFubini
open ActualPhysicalKJets20261026b
open PrincipalRealPositiveC20261202 (horizontalPoint)
open private anchor anchor_spec kernel_factor from ImbalancedChen.Part3ActualSignedGeometricContinuation

def observerFrame (one : Bool) : SL(2,ℤ) := if one then cuspOneMatrix else 1

private theorem inf_scaling (N : ℕ) [NeZero N] :
    normalizedScaling N (NeZero.pos N) (1 : SL(2,ℤ)) = 1 := by
  apply Subtype.ext
  rw [normalizedScaling_entries, cuspWidth_infinity N (NeZero.pos N)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem critical_physical_mode (N : ℕ) [NeZero N] (a : Parameters N) (one : Bool)
    (n : ℤ) (hn : n ≠ 0) (t y : ℝ) (hy : 0 < y) :
    testedMode N (parameterFrame a) (observerFrame one) n y hy (criticalPoint t) =
      radial n t y * nativeR a one n t := by
  have hc : nativeFrameOrbit N (parameterFrame a) = youngCuspEquiv N a := rfl
  cases one
  · simp only [testedMode, observerFrame, Bool.false_eq_true, if_false, inf_scaling, one_smul, hc]
    exact native_mode a false n hn t y hy
  · have H := native_sigmaOne a n hn t y hy
    rw [fourierCoeff_eq_intervalIntegral _ n (0 : ℝ)] at H
    simp only [div_one,one_smul,zero_add,smul_eq_mul,PowerSeedPeriodization.native_fourier_phase] at H
    have hhor (x : ℝ) : horizontal y hy x = horizontalPoint y hy x := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [horizontal, horizontalPoint]
    simp only [testedMode, observerFrame, if_true, hc, cuspFamily, Equiv.symm_apply_apply]
    rw [← H]
    apply intervalIntegral.integral_congr
    intro x _
    change fourierPhase n x * physicalFamily N t a
      (normalizedScaling N (NeZero.pos N) cuspOneMatrix • horizontalPoint y hy x) =
      fourierPhase n x * physicalFamily N t a
      (normalizedScaling N (NeZero.pos N) cuspOneMatrix • horizontal y hy x)
    rw [hhor]

/-- The manuscript coefficient |n|^(it) times the continued geometric
series. Both signs are used by the physical trace. -/
def printedR {N : ℕ} [NeZero N] (a : Parameters N) (one : Bool) (n : ℤ) (t : ℝ) : ℂ :=
  if hn : n = 0 then 0 else
    ((|(n : ℝ)| : ℝ) : ℂ)^((t : ℂ)*Complex.I) *
      continuedAt N (parameterFrame a) (observerFrame one) n hn t (criticalPoint t)

theorem nativeR_eq_geometric {N : ℕ} [NeZero N] (a : Parameters N) (one : Bool)
    (n : ℤ) (hn : n ≠ 0) (t : ℝ) :
    nativeR a one n t = gammaScale (criticalPoint t) * printedR a one n t := by
  obtain ⟨hy,hK,_⟩ := anchor_spec n hn t
  let y := anchor n hn t
  have H := critical_physical_mode N a one n hn t y hy
  have he : criticalPoint t-1/2 = (t : ℂ)*Complex.I := by unfold criticalPoint; ring
  have hk : nonzeroKExpression y n (criticalPoint t) =
      radial n t y * (gammaScale (criticalPoint t) * ((|(n : ℝ)| : ℝ) : ℂ)^((t : ℂ)*Complex.I)) := by
    rw [kernel_factor]
    dsimp [radial, physicalK]
    rw [he]
    ring
  have hr : radial n t y ≠ 0 := by
    intro hz
    exact hK (by rw [hk,hz,zero_mul])
  apply mul_left_cancel₀ hr
  calc
    _ = testedMode N (parameterFrame a) (observerFrame one) n y hy (criticalPoint t) := H.symm
    _ = continuedAt N (parameterFrame a) (observerFrame one) n hn t (criticalPoint t) *
        nonzeroKExpression y n (criticalPoint t) :=
      continuedAt_physical_mode N _ _ n hn t y hy
    _ = _ := by
      rw [printedR, dif_neg hn, hk]
      ring

end
end ImbalancedChen.Part3.GeometricCriticalEisenstein20261123
