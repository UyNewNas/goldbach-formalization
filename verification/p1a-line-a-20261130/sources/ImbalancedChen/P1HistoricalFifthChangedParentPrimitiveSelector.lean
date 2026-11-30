import ImbalancedChen.P1HistoricalFifthChangedParentCoprimeElimination
import ImbalancedChen.ResidueSelectorBudget

/-!
P1.5 primitive-discrepancy selector interface for the isolated changed-parent
physical coefficient.

SOURCE CANDIDATE / NOT YET COMPILED OR KERNEL ACCEPTED.

The common-minus-old physical coefficient is one-bounded on its literal
small-times-rough carrier.  Consequently its signed primitive discrepancy is
bounded by the unweighted sum of absolute primitive discrepancies.  The
existing uniform reduced-residue selector theorem then converts one manuscript
AP budget into a `2 * B` bound without a modulus-cardinality loss.

This module does not provide that AP budget.  It records the exact remaining
analytic supplier and keeps the numerical signed gain and reserves open.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentPrimitiveSelector
noncomputable section

open scoped Classical BigOperators
open ImbalancedChen.P1HistoricalFifthChangedParentDensityPerturbation
open ImbalancedChen.P1HistoricalFifthChangedParentRoughSupport
open ImbalancedChen.P1HistoricalFifthChangedParentDistributionDecomposition
open ImbalancedChen.P1HistoricalFifthChangedParentCoprimeElimination
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- Pair-coefficient attachment is the same sign-sensitive value used by the
density perturbation theorem. -/
theorem signAttachedCoefficient_eq_signAttachedValue
    (c betaMinus betaPlus : ℝ) :
    signAttachedCoefficient c betaMinus betaPlus =
      signAttachedValue c betaMinus betaPlus := by
  unfold signAttachedCoefficient signAttachedValue
  by_cases hc : 0 ≤ c <;> simp only [hc, if_true, if_false]

/-- Changing only the rough coefficient changes one attached physical pair by
at most the common small-weight envelope times the rough coefficient change. -/
theorem abs_signAttachedCoefficient_sub_le
    {c d betaMinus betaPlus M : ℝ}
    (hminus : |betaMinus| ≤ M) (hplus : |betaPlus| ≤ M) :
    |signAttachedCoefficient c betaMinus betaPlus -
        signAttachedCoefficient d betaMinus betaPlus| ≤
      M * |c - d| := by
  rw [signAttachedCoefficient_eq_signAttachedValue,
    signAttachedCoefficient_eq_signAttachedValue]
  exact abs_signAttachedValue_sub_le hminus hplus

/-- Every physical modulus is positive. -/
theorem changedParentPhysicalModuli_pos
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ changedParentPhysicalModuli
      rows4 licensed4 e q chi omega N cap w z) :
    0 < d := by
  change d ∈ smallRoughModuli (actualSmallRosserSupport N cap w)
    (changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z) at hd
  rcases Finset.mem_image.mp hd with ⟨⟨a, c⟩, hac, rfl⟩
  obtain ⟨ha, hc⟩ := Finset.mem_product.mp hac
  exact Nat.mul_pos
    (Nat.pos_of_ne_zero
      (actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha).1)
    (Nat.pos_of_ne_zero
      (changedParentRoughUnionModuli_roughPrimeSupportedAt
        rows4 licensed4 e q chi omega N cap w z hc).1)

/-- Every physical modulus is coprime to the target, so the selected residue
`N` is primitive modulo every displayed modulus. -/
theorem changedParentPhysicalModuli_coprime_target
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ changedParentPhysicalModuli
      rows4 licensed4 e q chi omega N cap w z) :
    d.Coprime N := by
  change d ∈ smallRoughModuli (actualSmallRosserSupport N cap w)
    (changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z) at hd
  rcases Finset.mem_image.mp hd with ⟨⟨a, c⟩, hac, rfl⟩
  obtain ⟨ha, hc⟩ := Finset.mem_product.mp hac
  exact (actualSmallRosserSupport_coprime_target N cap w ha).mul_left
    (changedParentRoughUnionModuli_coprime_target
      rows4 licensed4 e q chi omega N cap w z hc)

/-- The common-minus-old physical coefficient is one-bounded on every occupied
small-times-rough modulus, including a rough sign change through zero. -/
theorem changedParentPhysicalRho_difference_abs_le_one
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) {d : ℕ}
    (hd : d ∈ changedParentPhysicalModuli
      rows4 licensed4 e q chi omega N cap w z) :
    |changedParentCommonPhysicalRho
        rows4 licensed4 e q chi omega N cap w z L d -
      changedParentOldPhysicalRho
        rows4 licensed4 e q chi omega N cap w z L d| ≤ 1 := by
  change d ∈ smallRoughModuli (actualSmallRosserSupport N cap w)
    (changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z) at hd
  rcases Finset.mem_image.mp hd with ⟨⟨a, c⟩, hac, rfl⟩
  obtain ⟨ha, hc⟩ := Finset.mem_product.mp hac
  have hsmall : ∀ s ∈ actualSmallRosserSupport N cap w,
      SmallPrimeSupportedAt w s :=
    fun s hs => actualSmallRosserSupport_smallPrimeSupportedAt N cap w hs
  have hrough : ∀ r ∈ changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z,
      RoughPrimeSupportedAt w r :=
    fun r hr => changedParentRoughUnionModuli_roughPrimeSupportedAt
      rows4 licensed4 e q chi omega N cap w z hr
  unfold changedParentCommonPhysicalRho changedParentOldPhysicalRho
  rw [smallRoughRho_mul hsmall hrough
      (changedParentCommonRoughCoefficient
        rows4 licensed4 e q chi omega N cap w z)
      (actualSmallRosserMinus N cap w L)
      (actualSmallRosserPlus N cap w L) ha hc,
    smallRoughRho_mul hsmall hrough
      (changedParentOldRoughCoefficient
        rows4 licensed4 e q chi omega N cap w z)
      (actualSmallRosserMinus N cap w L)
      (actualSmallRosserPlus N cap w L) ha hc]
  unfold smallRoughPairCoefficient
  have hattach := abs_signAttachedCoefficient_sub_le
    (c := changedParentCommonRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z c)
    (d := changedParentOldRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z c)
    (M := 1)
    (actualSmallRosserMinus_abs_le_one N cap w L a)
    (actualSmallRosserPlus_abs_le_one N cap w L a)
  have hroughDifference :
      |changedParentCommonRoughCoefficient
          rows4 licensed4 e q chi omega N cap w z c -
        changedParentOldRoughCoefficient
          rows4 licensed4 e q chi omega N cap w z c| ≤ 1 := by
    rw [common_sub_oldRoughCoefficient_eq_changedParentDifference]
    exact_mod_cast changedParentRoughCoefficientDifference_abs_le_one
      rows4 licensed4 e q chi omega N cap w z c
  exact hattach.trans (by simpa only [one_mul] using hroughDifference)

/-- Strip the one-bounded changed-parent coefficient difference from the signed
primitive-discrepancy sum. -/
theorem abs_changedParentPrimitiveError_le_sum_abs_discrepancy
    (S : Finset ℕ) (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) :
    |changedParentPrimitiveError S weight rows4 licensed4
        e q chi omega N cap w z L| ≤
      ∑ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        |finitePrimitiveDiscrepancy S weight N d| := by
  unfold changedParentPrimitiveError
  calc
    |∑ d ∈ changedParentPhysicalModuli
        rows4 licensed4 e q chi omega N cap w z,
      (changedParentCommonPhysicalRho
          rows4 licensed4 e q chi omega N cap w z L d -
        changedParentOldPhysicalRho
          rows4 licensed4 e q chi omega N cap w z L d) *
        finitePrimitiveDiscrepancy S weight N d| ≤
      ∑ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        |(changedParentCommonPhysicalRho
            rows4 licensed4 e q chi omega N cap w z L d -
          changedParentOldPhysicalRho
            rows4 licensed4 e q chi omega N cap w z L d) *
          finitePrimitiveDiscrepancy S weight N d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        |finitePrimitiveDiscrepancy S weight N d| := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      calc
        |changedParentCommonPhysicalRho
              rows4 licensed4 e q chi omega N cap w z L d -
            changedParentOldPhysicalRho
              rows4 licensed4 e q chi omega N cap w z L d| *
            |finitePrimitiveDiscrepancy S weight N d| ≤
          1 * |finitePrimitiveDiscrepancy S weight N d| :=
            mul_le_mul_of_nonneg_right
              (changedParentPhysicalRho_difference_abs_le_one
                rows4 licensed4 e q chi omega N cap w z L hd)
              (abs_nonneg _)
        _ = |finitePrimitiveDiscrepancy S weight N d| := one_mul _

/-- A uniform AP budget over arbitrary canonical primitive selectors controls
the complete changed-parent primitive error with factor two and no cardinality
loss. -/
theorem abs_changedParentPrimitiveError_le_two_mul_of_uniform_selector
    (S : Finset ℕ) (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ)
    (M : ℕ → ℝ) (B : ℝ)
    (hE : ∀ selector : ℕ → ℕ,
      (∀ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        selector d ∈ finiteReducedResidues d) →
      (∑ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        |finiteCongruenceMass S weight (selector d) d - M d|) ≤ B) :
    |changedParentPrimitiveError S weight rows4 licensed4
        e q chi omega N cap w z L| ≤ 2 * B := by
  refine (abs_changedParentPrimitiveError_le_sum_abs_discrepancy
    S weight rows4 licensed4 e q chi omega N cap w z L).trans ?_
  exact sum_abs_finitePrimitiveDiscrepancy_le_two_mul_of_uniform_selector
    (changedParentPhysicalModuli
      rows4 licensed4 e q chi omega N cap w z)
    S weight M B
    (fun d hd => changedParentPhysicalModuli_pos
      rows4 licensed4 e q chi omega N cap w z hd)
    hE (fun _ => N)
    (fun d hd => (changedParentPhysicalModuli_coprime_target
      rows4 licensed4 e q chi omega N cap w z hd).symm)

/-- Final finite changed-parent estimate after exact coprime elimination and a
single explicit uniform-selector AP budget. -/
theorem abs_changedParent_outerCountDifference_realHalfProductSource_le_density_add_two_selector
    {b T : ℝ} (hb : 0 < b) (hT : 0 < T)
    (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ)
    (hwz : w ≤ z) (hzT : z ≤ T ^ (b / (1 + b)))
    (M : ℕ → ℝ) (B : ℝ)
    (hE : ∀ selector : ℕ → ℕ,
      (∀ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        selector d ∈ finiteReducedResidues d) →
      (∑ d ∈ changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z,
        |finiteCongruenceMass (realHalfProductSource b N T) weight
          (selector d) d - M d|) ≤ B) :
    |changedParentOuterCountDifference (realHalfProductSource b N T) weight
        rows4 licensed4 e q chi omega N cap w z L| ≤
      |finiteSourceMass (realHalfProductSource b N T) weight| *
        changedParentDensityBudget rows4 licensed4
          e q chi omega N cap w z L + 2 * B := by
  have houter :=
    abs_changedParent_outerCountDifference_realHalfProductSource_le_density_add_primitive
      hb hT weight rows4 licensed4 e q chi omega N cap w z L hwz hzT
  have hprimitive :=
    abs_changedParentPrimitiveError_le_two_mul_of_uniform_selector
      (realHalfProductSource b N T) weight rows4 licensed4
      e q chi omega N cap w z L M B hE
  exact houter.trans (add_le_add_right hprimitive _)

end
end ImbalancedChen.P1HistoricalFifthChangedParentPrimitiveSelector
