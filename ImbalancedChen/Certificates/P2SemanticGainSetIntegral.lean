import ImbalancedChen.Certificates.P2PairedSupportFubini
import ImbalancedChen.Certificates.P2SemanticGainSetIntegralCore
import ImbalancedChen.Certificates.P2ContinuousFibreFubini
import ImbalancedChen.P2PairedSemanticGainEnclosure
import Mathlib.Analysis.Normed.Group.Bounded

/-!
SOURCE ONLY; uncompiled. Imports denote the intended installation of the
adjacent candidates, not compiled suppliers.

The density below is the literal actual Buchstab extra gain times the
original Chen-quarter weight. It is continuous and bounded on the actual
positive compact box, integrable on every adopted support and on their
finite disjoint union. No target integral, enclosure, integrability, or
historical-domain identity is a premise.
-/

namespace ImbalancedChen.Certificates.PairedV2.FullMask.P2SemanticGainSetIntegral

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval
open P2HistoricalFibreBinding
open P2AdoptedUnion

/-- Specialization of the nonseparable coordinate-Fubini theorem to the
actual omega density. Integrability is proved above, not an input premise. -/
theorem support_semanticIntegral_eq_rowGainIntegral (r : Row) :
    (∫ x : Point in support r, semanticKernel x) =
      P2PairedFibreBuchstabVariableLower.FullMask.rowGainIntegral r := by
  simpa [semanticKernel, weight, gain,
    P2PairedFibreBuchstabVariableLower.FullMask.rowGainIntegral] using
      P2ContinuousFibreFubini.support_setIntegral_eq_fourfold r semanticKernel
        (integrableOn_semanticKernel_support r)

/-- Equality with the existing actual iterated row sum, with no assumed
coordinate identity, parent injection, or historical-domain identification. -/
theorem unionSemanticIntegral_eq_fullSemanticGain :
    unionSemanticIntegral = P2PairedSemanticGainEnclosure.fullSemanticGain := by
  rw [unionSemanticIntegral_eq_sum]
  unfold P2PairedSemanticGainEnclosure.fullSemanticGain
  exact Finset.sum_congr rfl (fun r _ => support_semanticIntegral_eq_rowGainIntegral r)

/-- The requested original rational endpoint also follows directly from
the existing actual iterated semantic gain comparison. -/
theorem unionSemanticIntegral_lower_via_semanticFubini :
    (55858378943374979 / 100000000000000000000 : ℝ) ≤ unionSemanticIntegral := by
  rw [unionSemanticIntegral_eq_fullSemanticGain]
  exact P2PairedSemanticGainEnclosure.fullSemanticGain_lower

theorem unionSemanticIntegral_lower :
    (55858378943374979 / 100000000000000000000 : ℝ) ≤ unionSemanticIntegral :=
  P2PairedSupportFubini.union_actual_enclosure.1.trans unionSemanticIntegral_ge_constant

theorem unionSemanticIntegral_adopted_lower :
    (558583 / 1000000000 : ℝ) ≤ unionSemanticIntegral := by
  have h : (558583 / 1000000000 : ℝ) ≤
      P2AdoptedUnion.unionIntegral := by
    rw [P2PairedSupportFubini.unionIntegral_eq_integral]
    exact adopted_extra_gross_lower
  exact h.trans unionSemanticIntegral_ge_constant

theorem unionSemanticIntegral_pos : 0 < unionSemanticIntegral :=
  lt_of_lt_of_le (by norm_num) unionSemanticIntegral_lower

theorem unionBuchstabIntegral_difference_lower :
    (55858378943374979 / 100000000000000000000 : ℝ) ≤
      unionBuchstabIntegral - unionHalfBaselineIntegral := by
  rw [unionBuchstabIntegral_sub_halfBaseline]
  exact unionSemanticIntegral_lower

end

end ImbalancedChen.Certificates.PairedV2.FullMask.P2SemanticGainSetIntegral
