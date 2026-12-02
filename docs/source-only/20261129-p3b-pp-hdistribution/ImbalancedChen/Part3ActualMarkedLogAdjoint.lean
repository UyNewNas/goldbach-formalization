import ImbalancedChen.Part3ActualLogHorocycleAdjoint
import ImbalancedChen.Part3ActualLogMeanRepresentative

/-! The actual logarithmic adjoint for a quotient vector whose original
constant-line projection vanishes. -/
namespace ImbalancedChen.Part3.ActualMarkedHorocycleSupport20261112

noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open ActualHorocycleSynthesisBound20261112 ActualLogHorocycleAdjoint20261112

/-- The full-line log-height adjoint for the actual, uncentered
representative of a nonzero signed packet. Its old volume-calibrated
residual projection vanishes. -/
theorem mean_zero_adjoint (N : ℕ) [NeZero N] (g : SL(2,ℤ)) {F : Gamma0OrbitSpace N → ℂ}
    (hf : MemLp F 2 (carrierPushforward N))
    (hzero : (ℂ ∙ constantL2 N).starProjection (hf.toLp F)=0) :
    (synthesis N g).adjoint (hf.toLp F) =ᵐ[volume] logMean N g F := by
  have Z : removeConstant N (hf.toLp F)=hf.toLp F := by
    change hf.toLp F-(ℂ ∙ constantL2 N).starProjection (hf.toLp F) = _
    rw [hzero,sub_zero]
  have H := log_adjoint_ae N g (hf.toLp F)
  rw [Z] at H
  exact H.trans (logMean_congr N g (Lp.memLp (hf.toLp F)) hf hf.coeFn_toLp)

end
end ImbalancedChen.Part3.ActualMarkedHorocycleSupport20261112
