import ImbalancedChen.P1HistoricalFifthChangedParentSignedCapBound
import ImbalancedChen.P1HistoricalBoundaryPolicyDifferenceSupport

/-!
P1.4 -> P1.5 changed-parent coefficient support on the actual rough-prime tree.

The comparison deliberately fixes the new common third policy and the complete
actual fifth owner bank on both sides.  It changes only the inherited fourth
seed used by the fifth finite maximum.  Consequently corrected second/third
fallback actions are not charged to the fifth changed-parent account.

This module proves support and unit coefficient size.  It does not prove a PP
mean estimate, an integral sensitivity bound, or the numerical reserve.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentCoefficientSupport
noncomputable section

open scoped Classical
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P1HistoricalFifthCommonExponentAdmission
open ImbalancedChen.P1HistoricalFifthGlobalOwnerGate
open ImbalancedChen.P1OriginalVariableFifthContinuation
open ImbalancedChen.P1OriginalFifthGrid400RefinedFullBoxCover
open ImbalancedChen.P2OriginalFourthCapProducerInterface
open ImbalancedChen.P5OriginalCommonRefinedConstructor

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- Original fifth finite maximum, but placed after the SAME common third
policy used by the new constructor.  This isolates only the fourth-parent
seed change. -/
def oldParentFifthLevel
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ) (pre : List ℕ) : ℝ :=
  N ^ ImbalancedChen.P1OriginalVariableFifthContinuation.exponent5
    e chi (refinedMesh q) omega N rows4 licensed4
    (globalOwners e q chi omega) (licensedRows e q chi omega) pre

/-- Hybrid policy used only for a clean difference decomposition: common
third branch, original fourth seed, actual common fifth owner bank. -/
def oldParentOnCommonBasePolicy
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ) : Bool → List ℕ → Bool :=
  firstExitDepthSplicePolicy 4
    (common3 (sourceData rows4 licensed4 e q chi omega) N)
    (frozenParityRosserPolicy false 5
      (oldParentFifthLevel rows4 licensed4 e q chi omega N))

/-- Away from the explicit changed-fourth-parent set, the hybrid old-seed
policy and the actual common fifth policy are literally equal. -/
theorem common_policy5_eq_oldParent_off_changed
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ)
    (positive : Bool) (history : List ℕ)
    (hgood : rosserAncestor 5 history ∉
      changedParentPrefixes rows4 licensed4 e q chi omega N) :
    oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega N positive history =
      ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
        (sourceData rows4 licensed4 e q chi omega) N positive history := by
  by_cases hlen : history.length ≤ 4
  · simp [oldParentOnCommonBasePolicy,
      ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5,
      firstExitDepthSplicePolicy, hlen]
  · have hfive : 5 ≤ history.length := by omega
    have hancestor : (rosserAncestor 5 history).length = 5 := by
      simp [rosserAncestor_length, Nat.min_eq_left hfive]
    have hexp := common_exponent5_eq_original_off_changed_parent
      rows4 licensed4 e q chi omega N (rosserAncestor 5 history) hancestor hgood
    have hlevel :
        oldParentFifthLevel rows4 licensed4 e q chi omega N
            (rosserAncestor 5 history) =
          ImbalancedChen.P5OriginalCommonRefinedConstructor.level5
            (sourceData rows4 licensed4 e q chi omega) N
            (rosserAncestor 5 history) := by
      unfold oldParentFifthLevel ImbalancedChen.P5OriginalCommonRefinedConstructor.level5
      exact (congrArg (fun x : ℝ => N ^ x) hexp).symm
    simp only [oldParentOnCommonBasePolicy,
      ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5,
      firstExitDepthSplicePolicy, if_neg hlen,
      frozenParityRosserPolicy, ancestorFrozenPolicy]
    rw [hlevel]

/-- Literal fixed Möbius coefficient difference caused only by replacing
the inherited fourth seed inside the common fifth policy. -/
def changedParentCoefficientDifference
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) (d : ℕ) : ℤ :=
  p1PolicyCoefficientDifference
    (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
    (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
    (roughPrimeUniverse N cap 0 z) d

theorem changedParent_coefficientDifference_abs_le_one
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) (d : ℕ) :
    |changedParentCoefficientDifference rows4 licensed4 e q chi omega N cap z d| ≤ 1 := by
  exact p1_policyCoefficientDifference_abs_le_one _ _ _ d

/-- Every nonzero changed-parent coefficient has an actual first-disagreement
history on the common rough-prime tree; its rank-five ancestor belongs to the
explicit changed-parent set and every selected prime divides this same d. -/
theorem changedParent_coefficientDifference_support
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) (d : ℕ)
    (hd : changedParentCoefficientDifference
      rows4 licensed4 e q chi omega N cap z d ≠ 0) :
    ∃ state ∈ p1SignedExitStates
        (p1CommonAdmissionPolicy
          (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
          (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ)))
        (fun _ => 1) [] true 1 (roughPrimeUniverse N cap 0 z),
      oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ)
          state.positive state.selectedPrefix ≠
        ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
          (sourceData rows4 licensed4 e q chi omega) (N : ℝ)
          state.positive state.selectedPrefix ∧
      rosserAncestor 5 state.selectedPrefix ∈
        changedParentPrefixes rows4 licensed4 e q chi omega (N : ℝ) ∧
      state.selectedPrefix ∈
        p1PrimeFactorHistoryCarrier (roughPrimeUniverse N cap 0 z) d := by
  unfold changedParentCoefficientDifference at hd
  apply p1_coefficientDifference_boundary_history_support
    (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
    (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
    (fun history => rosserAncestor 5 history ∈
      changedParentPrefixes rows4 licensed4 e q chi omega (N : ℝ))
    _ (fun _ => 1) (roughPrimeUniverse N cap 0 z)
    (roughPrimeUniverse_nodup N cap 0 z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) d hd
  intro positive history hgood
  exact common_policy5_eq_oldParent_off_changed
    rows4 licensed4 e q chi omega (N : ℝ) positive history hgood

/-- Finite modulus family charged only when an actual prime-factor history
has a changed rank-five parent. -/
def changedParentBoundaryModuli
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (p1PolicyUnionModuli
    (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
    (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
    (roughPrimeUniverse N cap 0 z)).filter
      (fun d => ∃ history ∈
        p1PrimeFactorHistoryCarrier (roughPrimeUniverse N cap 0 z) d,
        rosserAncestor 5 history ∈
          changedParentPrefixes rows4 licensed4 e q chi omega (N : ℝ))

theorem changedParent_difference_mem_boundaryModuli
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (z : ℝ) (d : ℕ)
    (hd : changedParentCoefficientDifference
      rows4 licensed4 e q chi omega N cap z d ≠ 0) :
    d ∈ changedParentBoundaryModuli
      rows4 licensed4 e q chi omega N cap z := by
  classical
  apply Finset.mem_filter.mpr
  constructor
  · by_contra hnot
    exact hd (p1_policyCoefficientDifference_zero_outside_union _ _ _ d hnot)
  · obtain ⟨state, _hstate, _hneq, hchanged, hfactor⟩ :=
      changedParent_coefficientDifference_support
        rows4 licensed4 e q chi omega N cap z d hd
    exact ⟨state.selectedPrefix, hfactor, hchanged⟩

end
end ImbalancedChen.P1HistoricalFifthChangedParentCoefficientSupport
