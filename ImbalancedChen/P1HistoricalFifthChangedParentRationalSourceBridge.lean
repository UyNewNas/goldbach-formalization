import ImbalancedChen.P1HistoricalFifthChangedParentPrimitiveSelector
import ImbalancedChen.CurvedRegionDiscrepancy

/-!
P1.5 exact rational-exponent bridge from the arbitrary-real half-product
source to the existing integer-power source and curved-discrepancy API.

SOURCE CANDIDATE / NOT YET COMPILED OR KERNEL ACCEPTED.

For a positive denominator, `realHalfProductSource (num / den)` and
`halfProductSource num den` have exactly the same finite members.  This is
only the already-proved real-power translation of the ordered bad region;
there is no approximation of the exponent and no change of endpoints.

Consequently the remaining changed-parent primitive term, specialized to the
actual counting weight one, is exactly a signed coefficient sum against the
existing half-product primitive discrepancies.  This is the finite interface
needed by `RectangleDiscrepancyAssembly` and `CurvedDiscrepancyReduction`.
No rectangle estimate, PP input, numerical saving, or reserve is asserted.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentRationalSourceBridge
noncomputable section

open scoped Classical BigOperators
open ImbalancedChen.P1HistoricalFifthChangedParentDensityPerturbation
open ImbalancedChen.P1HistoricalFifthChangedParentRoughSupport
open ImbalancedChen.P1HistoricalFifthChangedParentDistributionDecomposition
open ImbalancedChen.P1HistoricalFifthChangedParentCoprimeElimination
open ImbalancedChen.P1HistoricalFifthChangedParentPrimitiveSelector
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- At a positive rational denominator, the arbitrary-real source is
literally the pre-existing integer-power half-product source. -/
theorem halfProductSource_eq_realHalfProductSource_rational
    (num den N : ℕ) (T : ℝ) (hden : 0 < den) :
    halfProductSource num den N T =
      realHalfProductSource ((num : ℝ) / (den : ℝ)) N T := by
  ext m
  rw [mem_halfProductSource_iff_ordered_real_factors hden,
    mem_realHalfProductSource]
  rfl

/-- The finite primitive discrepancy on the real-source presentation is the
existing literal half-product congruence-minus-coprime discrepancy. -/
theorem finitePrimitiveDiscrepancy_realHalfProductSource_rational
    (num den N : ℕ) (T : ℝ) (d : ℕ) (hden : 0 < den) :
    finitePrimitiveDiscrepancy
        (realHalfProductSource ((num : ℝ) / (den : ℝ)) N T)
        (fun _ => (1 : ℝ)) N d =
      halfProductCongruenceMass num den N T d -
        halfProductCoprimeMass num den N T d / (Nat.totient d : ℝ) := by
  rw [← halfProductSource_eq_realHalfProductSource_rational
    num den N T hden]
  exact finitePrimitiveDiscrepancy_halfProductSource num den N T d

/-- Exact changed-parent primitive term after specializing the outer source to
its target rational exponent and the literal counting weight one. -/
theorem changedParentPrimitiveError_realHalfProductSource_one_eq
    (num den : ℕ) (T : ℝ) (hden : 0 < den)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) :
    changedParentPrimitiveError
        (realHalfProductSource ((num : ℝ) / (den : ℝ)) N T)
        (fun _ => (1 : ℝ)) rows4 licensed4
        e q chi omega N cap w z L =
      ∑ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        (changedParentCommonPhysicalRho
            rows4 licensed4 e q chi omega N cap w z L d -
          changedParentOldPhysicalRho
            rows4 licensed4 e q chi omega N cap w z L d) *
          (halfProductCongruenceMass num den N T d -
            halfProductCoprimeMass num den N T d /
              (Nat.totient d : ℝ)) := by
  unfold changedParentPrimitiveError
  apply Finset.sum_congr rfl
  intro d hd
  rw [finitePrimitiveDiscrepancy_realHalfProductSource_rational
    num den N T d hden]

/-- The changed-parent coefficient difference costs no factor larger than one,
so only the unweighted sum of literal half-product discrepancies remains. -/
theorem abs_changedParentPrimitiveError_realHalfProductSource_one_le
    (num den : ℕ) (T : ℝ) (hden : 0 < den)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) :
    |changedParentPrimitiveError
        (realHalfProductSource ((num : ℝ) / (den : ℝ)) N T)
        (fun _ => (1 : ℝ)) rows4 licensed4
        e q chi omega N cap w z L| ≤
      ∑ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        |halfProductCongruenceMass num den N T d -
          halfProductCoprimeMass num den N T d /
            (Nat.totient d : ℝ)| := by
  have h := abs_changedParentPrimitiveError_le_sum_abs_discrepancy
    (realHalfProductSource ((num : ℝ) / (den : ℝ)) N T)
    (fun _ => (1 : ℝ)) rows4 licensed4
    e q chi omega N cap w z L
  refine h.trans ?_
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro d hd
  rw [finitePrimitiveDiscrepancy_realHalfProductSource_rational
    num den N T d hden]

/-- Counting weight one has source mass equal to the actual finite source
cardinality. -/
theorem finiteSourceMass_one_eq_card (S : Finset ℕ) :
    finiteSourceMass S (fun _ => (1 : ℝ)) = (S.card : ℝ) := by
  simp [finiteSourceMass]

/-- Exact-coprime elimination plus the rational source bridge reduces the
complete changed-parent count change to the already-controlled density budget
and the existing half-product primitive discrepancy sum. -/
theorem abs_changedParent_outerCountDifference_rational_le_density_add_discrepancy
    (num den : ℕ) (T : ℝ)
    (hnum : 0 < num) (hden : 0 < den)
    (hT : 0 < T)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ)
    (hwz : w ≤ z)
    (hzT : z ≤ T ^
      (((num : ℝ) / (den : ℝ)) /
        (1 + (num : ℝ) / (den : ℝ)))) :
    |changedParentOuterCountDifference
        (realHalfProductSource ((num : ℝ) / (den : ℝ)) N T)
        (fun _ => (1 : ℝ)) rows4 licensed4
        e q chi omega N cap w z L| ≤
      ((realHalfProductSource ((num : ℝ) / (den : ℝ)) N T).card : ℝ) *
        changedParentDensityBudget rows4 licensed4
          e q chi omega N cap w z L +
      ∑ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        |halfProductCongruenceMass num den N T d -
          halfProductCoprimeMass num den N T d /
            (Nat.totient d : ℝ)| := by
  have hb : 0 < (num : ℝ) / (den : ℝ) := by
    positivity
  have houter :=
    abs_changedParent_outerCountDifference_realHalfProductSource_le_density_add_primitive
      hb hT (fun _ => (1 : ℝ)) rows4 licensed4
      e q chi omega N cap w z L hwz hzT
  rw [finiteSourceMass_one_eq_card,
    abs_of_nonneg (Nat.cast_nonneg _)] at houter
  have hprimitive :=
    abs_changedParentPrimitiveError_realHalfProductSource_one_le
      num den T hden rows4 licensed4
      e q chi omega N cap w z L
  exact houter.trans (add_le_add_left hprimitive _)

end
end ImbalancedChen.P1HistoricalFifthChangedParentRationalSourceBridge
