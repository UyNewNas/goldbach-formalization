import ImbalancedChen.Part3ActualPrincipalSpatialContinuity
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-! Spatial continuity of the original incoming profile, through its actual
principal/nonprincipal choice and literal positive-integer dilation. -/
noncomputable section
open scoped MatrixGroups UpperHalfPlane

namespace ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly

open Matrix Matrix.SpecialLinearGroup MatrixGroups

/-- The real determinant-one scaling matrix for `z ↦ d*z`. -/
def degeneracyDiagonal (d : ℕ) (hd : 0 < d) : SL(2, ℝ) :=
  ⟨!![Real.sqrt (d : ℝ), 0; 0, 1 / Real.sqrt (d : ℝ)], by
    have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hdr).ne'
    simp [Matrix.det_fin_two_of, hs]⟩

end ImbalancedChen.Part3.Gamma0DegeneracyMapSourceOnly

namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110
open ActualCharacterCriticalFamily20261110

def ordinary {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (z : ℍ) : ℂ :=
  if q = 1 then principalOrdinary s z else primitiveFamily χ s z

end ImbalancedChen.Part3.ActualYoungCriticalD20261110

namespace ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110
open ActualYoungCriticalD20261110 ActualCriticalCuspEvaluation20261110
open Gamma0DegeneracyMapSourceOnly

def incoming {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (d : ℕ+) (t : ℝ) (z : ℍ) : ℂ :=
  ordinary χ (criticalPoint t) (degeneracyDiagonal d d.pos • z)

end ImbalancedChen.Part3.ActualOrdinaryContinuousModes20261110

namespace ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110
open ActualOrdinaryContinuousModes20261110 ActualYoungCriticalD20261110
open Gamma0DegeneracyMapSourceOnly

theorem incoming_spatial {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (d : ℕ+) (t : ℝ) :
    Continuous (incoming χ d t) := by
  have hg : Continuous (fun z : ℍ => degeneracyDiagonal d d.pos • z) := by
    change Continuous (fun z : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ (degeneracyDiagonal d d.pos) • z)
    exact continuous_const_smul _
  unfold incoming ordinary
  by_cases h : q = 1
  · simpa only [if_pos h, Function.comp_def] using (principal_spatial t).comp hg
  · simpa only [if_neg h, Function.comp_def] using (primitive_character_spatial χ t).comp hg

end ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110
end
