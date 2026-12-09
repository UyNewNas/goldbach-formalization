import ImbalancedChen.P2OriginalFirstIntegralEndpoint
import ImbalancedChen.P4AOriginalCompactCertificateConsumer

/-!
F031 only: the original literal four-cost functional under the existing
ORIGINAL compact certificate premises. The actual first-integral endpoint,
the original entire-tail bound and the existing scalar budget are reused.

This bounded import route does not assert fresh acceptance of the All22
ordinary-root alias chain or any F037 density consumer. No new numerical
table, finite-cost model, first/tail premise or reserve is introduced.
-/
namespace ImbalancedChen.P4AOriginalCertificateBaseCost

noncomputable section
open scoped BigOperators
open P2FirstIntegralSeriesSourceOnly
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactCertificateConsumer
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open OriginalThirdFiniteReserveSourceOnly

/-- The same literal original U0 fits the four frozen positive endpoints.
All source, geometry, numeric and sum premises of the compact certificate
remain explicit; the two independent reserves are outside this bound. -/
theorem original_four_costs_le_baseUpper_sum
    (rows : List Row)
    (hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
    (hGeometry : ∀ row ∈ rows, GeometryOK row)
    (hNumeric : ∀ row ∈ rows, NumericOK row)
    (hSum : (rows.map Row.upper).sum = originalRemainderUpper) :
    4 / thirdPrefixTheta + originalFirstIntegral + actualExtendedThirdIdealFunctional ≤
      ((∑ i, P2OriginalCertificateBudget.baseUpper i : ℚ) : ℝ) := by
  have hfirst :=
    P2OriginalFirstIntegralEndpointSourceOnly.originalFirstIntegral_le_budget_base_one
  have hcompact : originalCompactThirdCorrection ≤
      (144590669409566793572719 / 2^80 : ℝ) :=
    (originalCompactThird_le_original_certificate
      rows hSource hGeometry hNumeric hSum).trans (by
        norm_num [q80, originalMixedUpper])
  have hthird := idealFunctional_le_compact_add_Tnew
  rw [P2OriginalCertificateBudget.baseUpper_sum_F031]
  norm_num [P2OriginalCertificateBudget.baseUpper] at hfirst
  norm_num [thirdPrefixTheta]
  linarith only [hfirst, hcompact, hthird]

/-- Reuse the existing readable F031 scalar comparison, with the same
actual functional and the same four finite certificate premises. -/
theorem original_four_costs_lt_readable_bound
    (rows : List Row)
    (hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
    (hGeometry : ∀ row ∈ rows, GeometryOK row)
    (hNumeric : ∀ row ∈ rows, NumericOK row)
    (hSum : (rows.map Row.upper).sum = originalRemainderUpper) :
    4 / thirdPrefixTheta + originalFirstIntegral + actualExtendedThirdIdealFunctional <
      (680932614173843 : ℝ) / 10^14 := by
  have hreadable : ((∑ i, P2OriginalCertificateBudget.baseUpper i : ℚ) : ℝ) <
      (680932614173843 : ℝ) / 10^14 := by
    have hcast : ((∑ i, P2OriginalCertificateBudget.baseUpper i : ℚ) : ℝ) <
        ((680932614173843 / 10^14 : ℚ) : ℝ) :=
      (Rat.cast_lt (K := ℝ)).mpr
        P2OriginalCertificateBudget.baseUpper_readable_bound_F031
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hcast
  exact (original_four_costs_le_baseUpper_sum
    rows hSource hGeometry hNumeric hSum).trans_lt hreadable

end
end ImbalancedChen.P4AOriginalCertificateBaseCost

#print axioms ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_le_baseUpper_sum
#print axioms ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_lt_readable_bound
