import ImbalancedChen.Part3Gamma0CompactQuotientMeasureDomination
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Compact pullback of actual quotient Lp vectors. -/

namespace ImbalancedChen.Part3.Gamma0CompactQuotientLocalLp20261025a

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal
open ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a
open ImbalancedChen.Part3.Gamma0CompactGlobalOverlap20261025a
open ImbalancedChen.Part3.Gamma0CompactQuotientMeasureDomination20261025a

/-- Actual compact pushforward Lp control, with no regularity of a
chosen quotient representative beyond its original MemLp condition. -/
theorem quotient_memLp_compact_pushforward (N : ℕ) [NeZero N]
    {K : Set UpperHalfPlane} (hK : IsCompact K)
    {p : ℝ≥0∞} {F : Gamma0OrbitSpace N → ℂ}
    (hF : MemLp F p (carrierPushforward N)) :
    MemLp F p (compactQuotientPushforward N K) :=
  hF.of_measure_le_smul (by simp) (compactQuotientPushforward_le N hK)

theorem quotient_memLp_pullback_compact (N : ℕ) [NeZero N]
    {K : Set UpperHalfPlane} (hK : IsCompact K)
    {p : ℝ≥0∞} {F : Gamma0OrbitSpace N → ℂ}
    (hF : MemLp F p (carrierPushforward N)) :
    MemLp (fun z => F (orbitProjection N z)) p
      ((volume : Measure UpperHalfPlane).restrict K) := by
  have hpush := quotient_memLp_compact_pushforward N hK hF
  exact hpush.comp_of_map (orbitProjection_measurable N).aemeasurable

end
end ImbalancedChen.Part3.Gamma0CompactQuotientLocalLp20261025a
