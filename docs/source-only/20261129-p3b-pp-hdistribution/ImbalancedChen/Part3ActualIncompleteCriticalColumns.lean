import ImbalancedChen.Part3ActualIncompleteCriticalGram
import ImbalancedChen.Part3ActualIncompleteEisensteinTransform
import ImbalancedChen.Part3ActualRegularEisensteinQuotient
import Batteries.Tactic.OpenPrivate

/-! Critical boundary values of the actual compact height generators. -/
namespace ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110

noncomputable section
open Set Filter Topology MeasureTheory Matrix Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups BigOperators Classical
open SmoothZeroHeightSeedProfiles20261026b ActualCharacterCuspExpansion20261110
open ActualCriticalCuspEvaluation20261110 ActualCriticalScatteringEntry20261110
open ActualIncompleteEisensteinTransform20261110 ActualContinuousSpatialProfiles20261110
open ActualRegularEisensteinQuotient20261110 ActualYoungCriticalCusps20261110
open ActualCuspDenominatorClasses20261110 AllNormalizedCuspAnnihilator20261026b
open Gamma0QuotientCellPushforward20261025a
open private moments from ImbalancedChen.Part3ActualIncompleteCriticalGram

theorem physical_boundary (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ : SmoothHeightSeed) (t : ℝ) :
    let U := quotientProfile ((youngCuspEquiv N).symm (nativeFrameOrbit N g)) t
    Integrable (fun u => star (zeroPoincare N h ψ.toHeightSeed u)*U u) (carrierPushforward N) ∧
    (∫ u,star (zeroPoincare N h ψ.toHeightSeed u)*U u ∂carrierPushforward N) =
      boundaryColumn N h ψ (frameIndex N g) t := by
  classical
  have T := (critical_parameters t).2
  obtain ⟨I,E⟩ := physical_zero_transform N g h ψ.toHeightSeed (criticalPoint t) T.1 T.2.2
  rw [descended_critical] at I E
  refine ⟨I,E.trans ?_⟩
  have he : nativeFrameOrbit N h = nativeFrameOrbit N g ↔ frameIndex N g = frameIndex N h := by
    simp only [frameIndex,(nativeCuspEquiv N).symm.injective.eq_iff,eq_comm]
  rw [(moments ψ t).1, (moments ψ t).2, entry_eq_matrix]
  unfold boundaryColumn
  by_cases e : frameIndex N g = frameIndex N h
  · simp only [if_pos e, if_pos (he.mpr e)]
  · simp only [if_neg e, if_neg (fun e' => e (he.mp e'))]

end
end ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110
