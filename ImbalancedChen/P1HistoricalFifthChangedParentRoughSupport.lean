import ImbalancedChen.P1HistoricalFifthChangedParentCoefficientSupport

/-!
P1.5 changed-parent coefficient support on the physical rough interval `[w,z)`.

Unlike the earlier all-primes-below-`z` audit carrier, this module keeps the
strict small/rough split used by the actual Rosser attachment.  It changes no
policy: both sides retain the common third policy and actual fifth owner bank;
only the inherited fourth seed differs.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentRoughSupport
noncomputable section

open scoped Classical
open ImbalancedChen.P1HistoricalFifthChangedParentCoefficientSupport
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P1HistoricalFifthCommonExponentAdmission
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- Fixed new-minus-old Möbius coefficient on the genuine rough interval. -/
def changedParentRoughCoefficientDifference
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (d : ℕ) : ℤ :=
  p1PolicyCoefficientDifference
    (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
    (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
    (roughPrimeUniverse N cap w z) d

/-- Exact common rough carrier for both old-seed and common-seed policies. -/
def changedParentRoughUnionModuli
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) : Finset ℕ :=
  p1PolicyUnionModuli
    (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
    (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
    (roughPrimeUniverse N cap w z)

theorem changedParentRoughCoefficientDifference_abs_le_one
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (d : ℕ) :
    |changedParentRoughCoefficientDifference
      rows4 licensed4 e q chi omega N cap w z d| ≤ 1 := by
  exact p1_policyCoefficientDifference_abs_le_one _ _ _ d

/-- A nonzero rough coefficient difference has a literal first-disagreement
history whose rank-five ancestor is in the explicit changed-parent set. -/
theorem changedParentRoughCoefficientDifference_support
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (d : ℕ)
    (hd : changedParentRoughCoefficientDifference
      rows4 licensed4 e q chi omega N cap w z d ≠ 0) :
    ∃ state ∈ p1SignedExitStates
        (p1CommonAdmissionPolicy
          (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
          (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
            (sourceData rows4 licensed4 e q chi omega) (N : ℝ)))
        (fun _ => 1) [] true 1 (roughPrimeUniverse N cap w z),
      oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ)
          state.positive state.selectedPrefix ≠
        ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
          (sourceData rows4 licensed4 e q chi omega) (N : ℝ)
          state.positive state.selectedPrefix ∧
      rosserAncestor 5 state.selectedPrefix ∈
        changedParentPrefixes rows4 licensed4 e q chi omega (N : ℝ) ∧
      state.selectedPrefix ∈
        p1PrimeFactorHistoryCarrier (roughPrimeUniverse N cap w z) d := by
  unfold changedParentRoughCoefficientDifference at hd
  apply p1_coefficientDifference_boundary_history_support
    (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
    (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
    (fun history => rosserAncestor 5 history ∈
      changedParentPrefixes rows4 licensed4 e q chi omega (N : ℝ))
    _ (fun _ => 1) (roughPrimeUniverse N cap w z)
    (roughPrimeUniverse_nodup N cap w z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) d hd
  intro positive history hgood
  exact common_policy5_eq_oldParent_off_changed
    rows4 licensed4 e q chi omega (N : ℝ) positive history hgood

/-- Rough moduli charged only when an actual prime-factor history has a
changed rank-five parent. -/
def changedParentRoughBoundaryModuli
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) : Finset ℕ := by
  classical
  exact (changedParentRoughUnionModuli
    rows4 licensed4 e q chi omega N cap w z).filter
      (fun d => ∃ history ∈
        p1PrimeFactorHistoryCarrier (roughPrimeUniverse N cap w z) d,
        rosserAncestor 5 history ∈
          changedParentPrefixes rows4 licensed4 e q chi omega (N : ℝ))

theorem changedParentRoughDifference_mem_boundaryModuli
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (d : ℕ)
    (hd : changedParentRoughCoefficientDifference
      rows4 licensed4 e q chi omega N cap w z d ≠ 0) :
    d ∈ changedParentRoughBoundaryModuli
      rows4 licensed4 e q chi omega N cap w z := by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · by_contra hnot
    exact hd (p1_policyCoefficientDifference_zero_outside_union _ _ _ d hnot)
  · obtain ⟨state, _hstate, _hneq, hchanged, hfactor⟩ :=
      changedParentRoughCoefficientDifference_support
        rows4 licensed4 e q chi omega N cap w z d hd
    exact ⟨state.selectedPrefix, hfactor, hchanged⟩

theorem changedParentRoughBoundaryModuli_subset_union
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) :
    changedParentRoughBoundaryModuli rows4 licensed4 e q chi omega N cap w z ⊆
      changedParentRoughUnionModuli rows4 licensed4 e q chi omega N cap w z := by
  intro d hd
  exact (Finset.mem_filter.mp hd).1

theorem changedParentRoughUnionModuli_squarefree
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z) : Squarefree d := by
  exact p1_policyUnionModuli_squarefree _ _ _
    (roughPrimeUniverse_nodup N cap w z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) hd

theorem changedParentRoughUnionModuli_coprime_target
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z) : d.Coprime N := by
  exact p1_policyUnionModuli_coprime_target _ _ _
    (roughPrimeUniverse_nodup N cap w z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) N
    (fun _ hp => mem_roughPrimeUniverse_not_dvd hp) hd

/-- Every modulus in the union is supported only by primes on or above `w`. -/
theorem changedParentRoughUnionModuli_roughPrimeSupportedAt
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z) : RoughPrimeSupportedAt w d := by
  refine ⟨(changedParentRoughUnionModuli_squarefree
    rows4 licensed4 e q chi omega N cap w z hd).ne_zero, ?_⟩
  intro p hp
  exact mem_roughPrimeUniverse_lower
    (p1_policyUnionModuli_primeFactors_mem _ _ _
      (roughPrimeUniverse_nodup N cap w z)
      (fun _ hprime => mem_roughPrimeUniverse_prime hprime) hd hp)

theorem changedParentRoughBoundaryModuli_roughPrimeSupportedAt
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ changedParentRoughBoundaryModuli
      rows4 licensed4 e q chi omega N cap w z) : RoughPrimeSupportedAt w d := by
  exact changedParentRoughUnionModuli_roughPrimeSupportedAt
    rows4 licensed4 e q chi omega N cap w z
    (changedParentRoughBoundaryModuli_subset_union
      rows4 licensed4 e q chi omega N cap w z hd)

end
end ImbalancedChen.P1HistoricalFifthChangedParentRoughSupport
