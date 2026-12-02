import ImbalancedChen.Part3ActualYoungCuspFamilyInitial

/-! The exact finite Cramer expansion of the physical Young profile. -/
namespace ImbalancedChen.Part3.ActualYoungCriticalProjection20261110

noncomputable section
open Complex Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualYoungCriticalD20261110
open ActualYoungDilationInverse20261110 ActualYoungCuspCoefficients20261110
open Gamma0DegeneracyMapSourceOnly

def dilationCoefficient {q L : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (j b : Div L) : ℂ :=
  (kernelMatrix χ s L).adjugate j b / ((kernelMatrix χ s L).det*levelFactor (q^2*L) (q*j.1) s)

def dilationFunction {q L : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hL : 0 < L)
    (b : Div L) (s : ℂ) (z : ℍ) : ℂ :=
  ordinary χ s (degeneracyDiagonal (dilation hL b) (dilation hL b).pos • z)

theorem D_as_dilations {q L : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hL : 0 < L)
    (j : Div L) (s : ℂ) (z : ℍ) :
    criticalD χ hL j s z = ∑ b : Div L,dilationCoefficient χ s j b*dilationFunction χ hL b s z := by
  classical
  rw [criticalD,Matrix.cramer_eq_adjugate_mulVec]
  change (∑ b : Div L, (kernelMatrix χ s L).adjugate j b*dilationFunction χ hL b s z)/_ = _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  unfold dilationCoefficient
  ring

end
end ImbalancedChen.Part3.ActualYoungCriticalProjection20261110
