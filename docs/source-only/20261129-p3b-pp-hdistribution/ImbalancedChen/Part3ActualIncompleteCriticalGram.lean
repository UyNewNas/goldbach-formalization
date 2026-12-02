import ImbalancedChen.Part3ActualIncompleteCriticalColumnNorms
import ImbalancedChen.Part3ActualIncompleteGramIntegrand

/-! The original critical scalar Gram integrand on the same compact tests. -/
namespace ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110

noncomputable section
open Set Filter Topology MeasureTheory Matrix Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups FourierTransform SchwartzMap BigOperators Classical
open SmoothZeroHeightSeedProfiles20261026b CompactHeightMellinInversion20261027
open NativeCuspCompactMellinSynthesis20261027 ActualCharacterCuspExpansion20261110
open ActualCriticalCuspEvaluation20261110 ActualCriticalScatteringEntry20261110
open ActualCriticalScatteringReciprocity20261110 ActualCriticalScatteringUnitarity20261110
open ActualIncompleteEisensteinTransform20261110 ActualIncompleteEisensteinGram20261110
open ActualIncompleteMellinFactors20261110

private theorem moments (ψ : SmoothHeightSeed) (t : ℝ) :
    moment ψ.toHeightSeed (criticalPoint t) = star (wave ψ t) ∧
    moment ψ.toHeightSeed (1-criticalPoint t) = star (wave ψ (-t)) := by
  simpa only [criticalPoint, mul_comm Complex.I] using critical_seed_moments ψ t

theorem gram_critical_eq (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) (t : ℝ) :
    gramIntegrand N g h ψ φ (1/2) t = wave φ t*boundaryColumn N h ψ (frameIndex N g) t := by
  have e : nativeFrameOrbit N h = nativeFrameOrbit N g ↔ frameIndex N g = frameIndex N h := by
    simp only [frameIndex,(nativeCuspEquiv N).symm.injective.eq_iff,eq_comm]
  simp only [gramIntegrand,(critical_parameters t).1,e,(moments ψ t).1,(moments ψ t).2,
    entry_eq_matrix,boundaryColumn,wave]

theorem gram_critical_integrable (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) :
    Integrable (gramIntegrand N g h ψ φ (1/2)) := by
  rw [show gramIntegrand N g h ψ φ (1/2) = (wave φ)*(boundaryColumn N h ψ (frameIndex N g))
    from funext (gram_critical_eq N g h ψ φ)]
  exact (wave_L2 φ).integrable_mul (boundaryColumn_L2 N h ψ _)

end
end ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110
