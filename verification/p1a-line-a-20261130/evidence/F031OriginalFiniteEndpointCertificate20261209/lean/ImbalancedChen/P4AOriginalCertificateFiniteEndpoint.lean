import ImbalancedChen.P4AOrdinaryRootFirstIntegral
import ImbalancedChen.P4AOriginalCertificateBaseCost
import ImbalancedChen.CurrentUpperEighteenBudget

/-!
F031 only: the actual finite third functional on the original buffer/mesh
schedule, using the already accepted original Python-certificate consumer.
The original ordinary Suzuki root is identified with its actual first
integral. One existing density-reserve quarter controls the actual uniform
approximation. This is the positive-side interface required by the original
joint schedule; no parent-six gain or physical-density bound is asserted.

The four finite certificate premises are carried unchanged. No numerical
table is rebuilt, and the separate compiler reserve is not consumed here.
-/
namespace ImbalancedChen.P4AOriginalCertificateFiniteEndpoint

noncomputable section
open scoped BigOperators
open P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactCertificateConsumer
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOrdinaryRootFirstIntegral20261024zSourceOnly
open OriginalThirdFiniteReserveSourceOnly

private theorem baseUpper_sum_cast_eq_original_positive_sum :
    ((∑ i, P2OriginalCertificateBudget.baseUpper i : ℚ) : ℝ) =
      ∑ i, currentUpperEighteenPositive i := by
  rw [P2OriginalCertificateBudget.baseUpper_sum_F031]
  norm_num [currentUpperEighteenPositive, Fin.sum_univ_succ]

/-- Identify the actual ordinary root before consuming the accepted U0
endpoint. The original full third integral already contains its tail. -/
theorem original_root_add_ideal_le_original_positive_sum
    (rows : List Row)
    (hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
    (hGeometry : ∀ row ∈ rows, GeometryOK row)
    (hNumeric : ∀ row ∈ rows, NumericOK row)
    (hSum : (rows.map Row.upper).sum = originalRemainderUpper) :
    P4ASameRhoCompact.originalOrdinaryRoot + actualExtendedThirdIdealFunctional ≤
      ∑ i, currentUpperEighteenPositive i := by
  rw [originalOrdinaryRoot_eq_constant_add_originalFirstIntegral]
  exact (P4AOriginalCertificateBaseCost.original_four_costs_le_baseUpper_sum
    rows hSource hGeometry hNumeric hSum).trans_eq
      baseUpper_sum_cast_eq_original_positive_sum

/-- The two conclusions of the original finite-positive interface, with
the same e0/m0 witness and the same original density-reserve quarter.
The first conclusion preserves the compact/tail source estimate needed by
the joint schedule; the second pays the actual ordinary-root finite cost.
Neither an approximation nor a first/tail bound is a caller assumption. -/
theorem exists_original_certificate_finite_positive_endpoint
    (rows : List Row)
    (hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
    (hGeometry : ∀ row ∈ rows, GeometryOK row)
    (hNumeric : ∀ row ∈ rows, NumericOK row)
    (hSum : (rows.map Row.upper).sum = originalRemainderUpper) :
    ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ 1 / 384 ∧ ∃ m0 : ℕ,
      ∀ e : ℝ, 0 ≤ e → e ≤ e0 → ∀ m : ℕ, m0 ≤ m →
        (actualExtendedThirdFiniteFunctional e m ≤ originalCompactThirdCorrection +
          (319683857488126290909150567 / 2^111 : ℝ) + originalDensityReserve / 4) ∧
        (P4ASameRhoCompact.originalOrdinaryRoot + actualExtendedThirdFiniteFunctional e m ≤
          (∑ i, currentUpperEighteenPositive i) + originalDensityReserve / 4) := by
  obtain ⟨e0, he0, he0max, m0, happ⟩ :=
    actualExtendedThirdFiniteFunctional_uniform_approx
      (by norm_num [originalDensityReserve] : 0 < originalDensityReserve / 4)
  have hroot := original_root_add_ideal_le_original_positive_sum
    rows hSource hGeometry hNumeric hSum
  refine ⟨e0, he0, he0max, m0, ?_⟩
  intro e he0' he m hm
  have hdiff : actualExtendedThirdFiniteFunctional e m -
      actualExtendedThirdIdealFunctional ≤ originalDensityReserve / 4 :=
    (le_abs_self _).trans (happ e he0' he m hm)
  have hfinite : actualExtendedThirdFiniteFunctional e m ≤
      actualExtendedThirdIdealFunctional + originalDensityReserve / 4 := by
    linarith only [hdiff]
  constructor
  · linarith only [hfinite, idealFunctional_le_compact_add_Tnew]
  · linarith only [hfinite, hroot]

end
end ImbalancedChen.P4AOriginalCertificateFiniteEndpoint

#print axioms ImbalancedChen.P4AOriginalCertificateFiniteEndpoint.original_root_add_ideal_le_original_positive_sum
#print axioms ImbalancedChen.P4AOriginalCertificateFiniteEndpoint.exists_original_certificate_finite_positive_endpoint
