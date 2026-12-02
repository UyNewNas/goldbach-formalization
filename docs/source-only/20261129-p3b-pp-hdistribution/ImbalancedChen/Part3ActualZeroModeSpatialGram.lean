import ImbalancedChen.Part3ActualNativeHorizontalEdges
import ImbalancedChen.Part3ActualIncompletePhysicalContourLimit

/-! The physical continuous and residual Gram of the original compact generators. -/
namespace ImbalancedChen.Part3.ActualZeroModeSpatialGram20261112

noncomputable section
open Set Filter Topology Complex MeasureTheory Matrix
open scoped UpperHalfPlane MatrixGroups BigOperators Interval Classical
open ActualIncompleteContinuousGram20261110 ActualIncompleteResidualContour20261110
open Gamma0ActualConstantMode20261025a AllNormalizedCuspAnnihilator20261026b
open SmoothZeroHeightSeedProfiles20261026b OriginalFrameZeroSeedMellin20261027

/-- The actual full cusp-summed Gram, including its sole constant
projection on these generators, the full real line and 1/(4π).
The spectral coordinates in physicalProduct are the genuine quotient
pairings of the sharp compact Poincaré vectors. -/
theorem spatial_gram (N : ℕ) [NeZero N] (h g : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) :
    let V := frameZeroSeedL2 N (NeZero.pos N) h ψ.toHeightSeed
    let W := frameZeroSeedL2 N (NeZero.pos N) g φ.toHeightSeed
    inner ℂ V W = (4*Real.pi)⁻¹ • (∫ t : ℝ,physicalProduct N h g ψ φ t) +
      inner ℂ V ((ℂ ∙ constantL2 N).starProjection W) := by
  have A := (native_horizontal_edges_vanish N g h ψ φ).const_smul ((2*Real.pi)⁻¹ : ℝ)
  have H := tendsto_nhds_unique A (physical_contour_limit N g h ψ φ)
  simp only [smul_zero] at H
  dsimp only
  linear_combination H

end
end ImbalancedChen.Part3.ActualZeroModeSpatialGram20261112
