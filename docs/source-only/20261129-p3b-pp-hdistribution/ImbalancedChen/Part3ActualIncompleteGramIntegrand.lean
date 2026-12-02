import ImbalancedChen.Part3ActualCompactHeightMellinMoments
import ImbalancedChen.Part3ActualCriticalScatteringEntry

/-! The original scalar Gram integrand on the actual moving cusp family. -/
namespace ImbalancedChen.Part3.ActualIncompleteEisensteinGram20261110

noncomputable section
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Classical
open ActualCharacterCuspExpansion20261110 ActualYoungCriticalCusps20261110
open ActualCriticalScatteringEntry20261110 ActualIncompleteEisensteinTransform20261110
open SmoothZeroHeightSeedProfiles20261026b CompactHeightMellinInversion20261027
open NativeCuspCompactMellinSynthesis20261027

def gramIntegrand (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed)
    (σ t : ℝ) : ℂ :=
  let s := verticalParameter σ t
  mellinAngular φ σ t*((if nativeFrameOrbit N h = nativeFrameOrbit N g then moment ψ.toHeightSeed s else 0) +
    continuedEntry N (NeZero.pos N) g h s*moment ψ.toHeightSeed (1-s))

end
end ImbalancedChen.Part3.ActualIncompleteEisensteinGram20261110
