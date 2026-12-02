import ImbalancedChen.Part3ActualResidualVolumeNormalization
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The native pole is the coefficient of the physical constant projection. -/
namespace ImbalancedChen.Part3.OriginalResidualPoincarePackets20261110

noncomputable section
open Set Complex MeasureTheory
open Gamma0ActualConstantMode20261025a Gamma0QuotientCellPushforward20261025a
open ActualCharacterCuspExpansion20261110 ActualNativeResidualChannel20261110
open ActualResidualVolumeNormalization20261110

/-- Every cusp's computed residue has exactly the physical Hilbert
projection normalization for the constant vector. -/
theorem actual_residual_projection (N : ℕ) [NeZero N] (a : NativeCusps N) (V : QuotientL2 N) :
    (ℂ ∙ constantL2 N).starProjection V =
      (nativeResidue N a*(∫ u,V u ∂carrierPushforward N)) • constantL2 N := by
  rw [Submodule.starProjection_singleton,constantL2_inner,constantL2_norm_sq,native_residue_inverse_volume]
  congr 1
  rw [div_eq_mul_inv]
  exact mul_comm _ _

end
end ImbalancedChen.Part3.OriginalResidualPoincarePackets20261110
