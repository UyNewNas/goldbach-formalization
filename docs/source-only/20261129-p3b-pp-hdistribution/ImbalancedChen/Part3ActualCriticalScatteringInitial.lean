import ImbalancedChen.Part3ActualNativeScatteringConstant
import ImbalancedChen.Part3ActualCompletedCharacterCurveMeans

/-! Height-one subtraction singles out the same original scattering
entry on its initial half-plane of absolute convergence. -/
namespace ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110

noncomputable section
open Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
open ActualCompletedCurveMeans20261110
open ActualParabolicScatteringRows20261110 ActualNativeScatteringConstant20261110
open ActualYoungCriticalCusps20261110 ActualCharacterCuspExpansion20261110
open Gamma0GeneralCuspUnitPeriod20261025a
open PrincipalRealPositiveC20261202 (horizontalPoint)

def horocycleMean (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (y : ℝ) (hy : 0 < y) (s : ℂ) : ℂ :=
  curveMean (fun x => normalizedScaling N hN h • horizontalPoint y hy x)
    (cuspFamily N (nativeFrameOrbit N g)) s

def continuedEntry (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ)) (s : ℂ) : ℂ :=
  horocycleMean N hN g h 1 zero_lt_one s - incoming N g h s 1

theorem continuedEntry_initial (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (s : ℂ) (hs : 1 < s.re) : continuedEntry N hN g h s = scatteringEntry N g h s := by
  rw [continuedEntry,horocycleMean,curveMean,cuspFamily_initial_constant_term N hN g h s hs]
  simp

end
end ImbalancedChen.Part3.ActualCriticalScatteringEntry20261110
