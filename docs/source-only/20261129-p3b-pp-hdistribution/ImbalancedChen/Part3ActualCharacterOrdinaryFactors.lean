import ImbalancedChen.Part3ActualYoungOrdinaryParameter

/-! The original parameter-only scalar of both actual ordinary branches. -/
namespace ImbalancedChen.Part3.ActualCharacterScatteringReflection20261110

noncomputable section
open Complex UpperHalfPlane
open scoped UpperHalfPlane
open ActualYoungCriticalD20261110 ActualCharacterCriticalFamily20261110
open CompletedActualEisensteinIdentity20261025a

def completedPart {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (z : ℍ) : ℂ :=
  if q = 1 then completedActualEisenstein s z else completedFamily χ s z

def ordinaryScale {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if q = 1 then (Real.pi : ℂ)^s/Complex.Gamma s*
    reciprocalL (1 : DirichletCharacter ℂ 1) (2*s) else uncompletionFactor χ s

theorem ordinary_factors {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (z : ℍ) :
    ordinary χ s z = ordinaryScale χ s*completedPart χ s z := by
  by_cases h : q = 1 <;> simp [ordinary,ordinaryScale,completedPart,h,principalOrdinary,primitiveFamily]

end
end ImbalancedChen.Part3.ActualCharacterScatteringReflection20261110
