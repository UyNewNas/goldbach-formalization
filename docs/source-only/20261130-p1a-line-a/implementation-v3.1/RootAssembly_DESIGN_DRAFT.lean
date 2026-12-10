import ProviderCatalog
import ImbalancedChen.P4AOriginalCertificateFiniteEndpoint

/-! Uncompiled design draft. The accepted original four consumers are reused
    directly; each row group may use different local I/L catalogs. -/
open ImbalancedChen
open scoped BigOperators
open P2FirstIntegralSeriesSourceOnly P2OriginalCompactPrimitive2DSoundness
open P2OriginalCompactPrimitive2DCap
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactCertificateConsumer P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition OriginalThirdFiniteReserveSourceOnly
open P4AOriginalCertificateBaseCost P4AOriginalCertificateFiniteEndpoint
namespace F031V31

/-- The certificate itself is an explicit parameter. All four claims refer
to this exact list, not separately constructed copies. -/
structure GroupFacts (xs : List Row) (rects : List Rect) (charge : ℤ) : Prop where
  source : xs.map Row.rect=rects
  geometry : ∀ row ∈ xs, GeometryOK row
  numeric : ∀ row ∈ xs, NumericOK row
  sum : (xs.map Row.upper).sum=charge

theorem groupFromChecks
    (ints : List (IKey × (ℤ × ℤ))) (logs : List (ℚ × I80))
    (hI : ∀ e ∈ ints, integralAt e.1=e.2)
    (hL : logs.all (fun e => checkLog e.1 e.2)=true)
    (xs : List Row) (rects : List Rect) (charge : ℤ)
    (hSource : xs.map Row.rect=rects)
    (hSum : (xs.map Row.upper).sum=charge)
    (hG : xs.all (geometryCheck (logCatalog logs))=true)
    (hN : xs.all (numericCheck (integralCatalog ints) (logCatalog logs))=true) :
    GroupFacts xs rects charge := by
  obtain ⟨hg,hn⟩ := rowGroup_sound ints logs hI hL xs hG hN
  exact ⟨hSource,hg,hn,hSum⟩

theorem groupAppend (xs ys : List Row) (rx ry : List Rect) (sx sy : ℤ)
    (hx : GroupFacts xs rx sx) (hy : GroupFacts ys ry sy) :
    GroupFacts (xs++ys) (rx++ry) (sx+sy) := by
  obtain ⟨hg,hn⟩ := row_join xs ys hx.geometry hy.geometry hx.numeric hy.numeric
  exact ⟨row_map_join xs ys rx ry hx.source hy.source,hg,hn,
    row_sum_join xs ys sx sy hx.sum hy.sum⟩

theorem groupTransport (xs : List Row) (r s : List Rect) (a b : ℤ)
    (h : GroupFacts xs r a) (hr : r=s) (hs : a=b) : GroupFacts xs s b := by
  subst s
  subst b
  exact h

-- Root targets have their exact frozen types; only the GroupFacts premise
-- remains here. It must be constructed from checked data and original source.
theorem compactOfGroup (xs : List Row)
    (h : GroupFacts xs ((fixedRows.drop 18).map toRect) originalRemainderUpper) :
    originalCompactThirdCorrection ≤ (11960259849166 : ℝ) / 100000000000000 :=
  originalCompactThird_le_frozen_compact_upper xs h.source h.geometry h.numeric h.sum

theorem exactOfGroup (xs : List Row)
    (h : GroupFacts xs ((fixedRows.drop 18).map toRect) originalRemainderUpper) :
    4 / thirdPrefixTheta + originalFirstIntegral + actualExtendedThirdIdealFunctional ≤
      ((∑ i, P2OriginalCertificateBudget.baseUpper i : ℚ) : ℝ) :=
  original_four_costs_le_baseUpper_sum xs h.source h.geometry h.numeric h.sum

theorem readableOfGroup (xs : List Row)
    (h : GroupFacts xs ((fixedRows.drop 18).map toRect) originalRemainderUpper) :
    4 / thirdPrefixTheta + originalFirstIntegral + actualExtendedThirdIdealFunctional <
      (680932614173843 : ℝ) / 10^14 :=
  original_four_costs_lt_readable_bound xs h.source h.geometry h.numeric h.sum

theorem finiteOfGroup (xs : List Row)
    (h : GroupFacts xs ((fixedRows.drop 18).map toRect) originalRemainderUpper) :
    ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ 1 / 384 ∧ ∃ m0 : ℕ,
      ∀ (e : ℝ), 0 ≤ e → e ≤ e0 → ∀ (m : ℕ), m0 ≤ m →
        (actualExtendedThirdFiniteFunctional e m ≤ originalCompactThirdCorrection +
          (319683857488126290909150567 / 2^111 : ℝ) + originalDensityReserve / 4) ∧
        (P4ASameRhoCompact.originalOrdinaryRoot + actualExtendedThirdFiniteFunctional e m ≤
          (∑ i, currentUpperEighteenPositive i) + originalDensityReserve / 4) :=
  exists_original_certificate_finite_positive_endpoint xs h.source h.geometry h.numeric h.sum

end F031V31
#print axioms F031V31.groupFromChecks
#print axioms F031V31.groupAppend
#print axioms F031V31.groupTransport
#print axioms F031V31.compactOfGroup
#print axioms F031V31.exactOfGroup
#print axioms F031V31.readableOfGroup
#print axioms F031V31.finiteOfGroup
