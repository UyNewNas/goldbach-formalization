import ImbalancedChen.P1HistoricalFifthChangedParentCoefficientSupport

/-!
Exact fixed-coefficient identities for the isolated fifth changed-parent step.

The new-minus-old coefficient is fixed before integer evaluation.  The full
union sum is reduced, without approximation, to moduli having an actual
prime-factor history whose rank-five ancestor lies in `changedParentPrefixes`.
This is the algebraic coefficient interface needed before a PP mean bound.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentCoefficientIdentity
noncomputable section

open scoped Classical BigOperators
open ImbalancedChen.P1HistoricalFifthChangedParentCoefficientSupport
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- Exact union of the old-seed/common-seed retained moduli. -/
def changedParentUnionModuli
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) : Finset ℕ :=
  p1PolicyUnionModuli
    (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
    (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
    (roughPrimeUniverse N cap 0 z)

theorem changedParentBoundaryModuli_subset_union
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) :
    changedParentBoundaryModuli rows4 licensed4 e q chi omega N cap z ⊆
      changedParentUnionModuli rows4 licensed4 e q chi omega N cap z := by
  intro d hd
  exact (Finset.mem_filter.mp hd).1

/-- Every modulus in the exact changed-parent union is squarefree and
coprime to the target, because it is built from the target-deleted rough
prime carrier. -/
theorem changedParent_union_squarefree_coprime
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) {d : ℕ}
    (hd : d ∈ changedParentUnionModuli
      rows4 licensed4 e q chi omega N cap z) :
    Squarefree d ∧ d.Coprime N := by
  constructor
  · exact p1_policyUnionModuli_squarefree _ _ _
      (roughPrimeUniverse_nodup N cap 0 z)
      (fun _ hp => mem_roughPrimeUniverse_prime hp) hd
  · exact p1_policyUnionModuli_coprime_target _ _ _
      (roughPrimeUniverse_nodup N cap 0 z)
      (fun _ hp => mem_roughPrimeUniverse_prime hp) N
      (fun _ hp => mem_roughPrimeUniverse_not_dvd hp) hd

/-- The actual retained-polynomial change is exactly a fixed coefficient
sum over changed-parent boundary moduli.  Moduli in the larger union but
outside this boundary have coefficient zero by the support theorem. -/
theorem changedParent_polynomial_sub_eq_boundary_sum
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) (h : ℕ → ℝ) :
    firstExitRetainedPolynomial
        (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
          (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
        h [] true 1 (roughPrimeUniverse N cap 0 z) -
      firstExitRetainedPolynomial
        (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
        h [] true 1 (roughPrimeUniverse N cap 0 z) =
    ∑ d ∈ changedParentBoundaryModuli
        rows4 licensed4 e q chi omega N cap z,
      (changedParentCoefficientDifference
        rows4 licensed4 e q chi omega N cap z d : ℝ) *
        d.primeFactors.prod h := by
  have hexact :
      firstExitRetainedPolynomial
          (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
            (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
          h [] true 1 (roughPrimeUniverse N cap 0 z) -
        firstExitRetainedPolynomial
          (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
          h [] true 1 (roughPrimeUniverse N cap 0 z) =
      ∑ d ∈ changedParentUnionModuli
          rows4 licensed4 e q chi omega N cap z,
        (changedParentCoefficientDifference
          rows4 licensed4 e q chi omega N cap z d : ℝ) *
          d.primeFactors.prod h := by
    simpa only [changedParentUnionModuli, changedParentCoefficientDifference] using
      (p1_retainedPolynomial_sub_eq_union_coefficient_sum
        (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
        (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
          (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
        h (roughPrimeUniverse N cap 0 z)
        (roughPrimeUniverse_nodup N cap 0 z)
        (fun _ hp => mem_roughPrimeUniverse_prime hp))
  rw [hexact]
  symm
  apply Finset.sum_subset
    (changedParentBoundaryModuli_subset_union
      rows4 licensed4 e q chi omega N cap z)
  intro d _hdUnion hnotBoundary
  have hz : changedParentCoefficientDifference
      rows4 licensed4 e q chi omega N cap z d = 0 := by
    by_contra hne
    exact hnotBoundary (changedParent_difference_mem_boundaryModuli
      rows4 licensed4 e q chi omega N cap z d hne)
  simp only [hz, Int.cast_zero, zero_mul]

/-- Integer evaluation of that same fixed coefficient is an exact physical
divisor sum over changed-parent boundary moduli, including `n = 0`. -/
theorem changedParent_integer_evaluation_eq_boundary_divisor_sum
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) (n : ℤ) :
    firstExitRetainedPolynomial
        (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
          (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
        (integerDivisorIndicator n) [] true 1 (roughPrimeUniverse N cap 0 z) -
      firstExitRetainedPolynomial
        (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
        (integerDivisorIndicator n) [] true 1 (roughPrimeUniverse N cap 0 z) =
    physicalDivisorSum
      (changedParentBoundaryModuli rows4 licensed4 e q chi omega N cap z)
      (fun d => (changedParentCoefficientDifference
        rows4 licensed4 e q chi omega N cap z d : ℝ)) n.natAbs := by
  rw [changedParent_polynomial_sub_eq_boundary_sum
    rows4 licensed4 e q chi omega N cap z (integerDivisorIndicator n)]
  unfold physicalDivisorSum
  apply Finset.sum_congr rfl
  intro d hd
  have hUnion : d ∈ changedParentUnionModuli
      rows4 licensed4 e q chi omega N cap z :=
    changedParentBoundaryModuli_subset_union
      rows4 licensed4 e q chi omega N cap z hd
  rw [primeFactors_prod_integerDivisorIndicator
    (changedParent_union_squarefree_coprime
      rows4 licensed4 e q chi omega N cap z hUnion).1 n]
  by_cases hdn : d ∣ n.natAbs <;> simp [hdn]

end
end ImbalancedChen.P1HistoricalFifthChangedParentCoefficientIdentity
