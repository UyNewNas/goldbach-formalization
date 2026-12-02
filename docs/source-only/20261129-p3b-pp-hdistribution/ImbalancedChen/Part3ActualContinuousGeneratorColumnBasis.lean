import ImbalancedChen.Part3ActualReflectedHorocycleWave
import ImbalancedChen.Part3ActualCuspDenominatorClasses
import Batteries.Tactic.OpenPrivate

/-! The original cusp indexing and the physical conjugated column of
one centered seed in the AngularL2 carrier. -/
namespace ImbalancedChen.Part3.ActualContinuousGeneratorColumns20261112

noncomputable section
open Set Filter Topology MeasureTheory Matrix Complex
open scoped MatrixGroups UpperHalfPlane BigOperators Classical
open ActualHorocycleSynthesisBound20261112
open AngularFourierUnitary20261026b SmoothZeroHeightSeedProfiles20261026b
open ActualIncompleteCriticalColumns20261110
open ActualCuspDenominatorClasses20261110 ActualCharacterCuspExpansion20261110
open private reflectedValue reflected_memLp from ImbalancedChen.Part3ActualReflectedHorocycleWave

def cuspIndex (N : ℕ) [NeZero N] : Parameters N ≃ CuspRowClass N :=
  (youngCuspEquiv N).trans (nativeCuspEquiv N).symm

theorem cuspIndex_apply (N : ℕ) [NeZero N] (a : Parameters N) :
    cuspIndex N a = frameIndex N (parameterFrame a) := rfl

private def columnVector (N : ℕ) [NeZero N] (h : SL(2,ℤ)) (ψ : SmoothHeightSeed) (b : CuspRowClass N) :
    AngularL2 :=
  (if b=frameIndex N h then waveVector ψ else 0)+reflectedVector N b (frameIndex N h) ψ

private theorem columnVector_ae (N : ℕ) [NeZero N] (h : SL(2,ℤ)) (ψ : SmoothHeightSeed) (b : CuspRowClass N) :
    (columnVector N h ψ b : ℝ → ℂ) =ᵐ[angularMeasure] fun t => star (boundaryColumn N h ψ b t) := by
  classical
  have R := (reflected_memLp N b (frameIndex N h) ψ).coeFn_toLp
  by_cases e : b=frameIndex N h
  · filter_upwards [waveVector_ae ψ,R,Lp.coeFn_add (waveVector ψ) (reflectedVector N b (frameIndex N h) ψ)]
      with t hw hr ha
    simp only [columnVector,if_pos e,ha,Pi.add_apply,hw,show reflectedVector N b (frameIndex N h) ψ t = _ from hr,
      reflectedValue,boundaryColumn,star_add,star_mul',star_star]
  · filter_upwards [R] with t hr
    simp only [columnVector,boundaryColumn,if_neg e,zero_add,star_mul',star_star,
      show reflectedVector N b (frameIndex N h) ψ t = _ from hr,reflectedValue]

end
end ImbalancedChen.Part3.ActualContinuousGeneratorColumns20261112
