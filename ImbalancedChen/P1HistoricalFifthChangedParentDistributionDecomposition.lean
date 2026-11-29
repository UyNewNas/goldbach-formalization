import ImbalancedChen.P1HistoricalFifthChangedParentDensityPerturbation
import ImbalancedChen.RealPhysicalUpperWeightBridge

/-!
P1.5 exact finite distribution decomposition for the isolated fifth
changed-parent step.

The common and old coefficients use the same actual small Rosser weights, the
same physical small/rough carrier and the same finite outer source.  Their
weighted divisor-sum difference is decomposed exactly into:

* finite source mass times the already controlled physical-density change;
* the coprime-normalization difference;
* the primitive residue-class discrepancy difference.

The last two terms remain explicit.  This module therefore does not assume or
manufacture the manuscript PP mean estimate, a numerical saving, or a reserve.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentDistributionDecomposition
noncomputable section

set_option maxHeartbeats 1000000

open scoped Classical BigOperators
open ImbalancedChen.P1HistoricalFifthChangedParentDensityPerturbation
open ImbalancedChen.P1HistoricalFifthChangedParentRoughSupport
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- The literal common physical carrier for both policies. -/
def changedParentPhysicalModuli
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) : Finset ℕ :=
  smallRoughModuli (actualSmallRosserSupport N cap w)
    (changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z)

/-- Actual physical coefficient with the original fourth seed. -/
def changedParentOldPhysicalRho
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) : ℕ → ℝ :=
  smallRoughRho (actualSmallRosserSupport N cap w)
    (changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z)
    (changedParentOldRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z)
    (actualSmallRosserMinus N cap w L)
    (actualSmallRosserPlus N cap w L)

/-- Actual physical coefficient with the common fourth seed. -/
def changedParentCommonPhysicalRho
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) : ℕ → ℝ :=
  smallRoughRho (actualSmallRosserSupport N cap w)
    (changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z)
    (changedParentCommonRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z)
    (actualSmallRosserMinus N cap w L)
    (actualSmallRosserPlus N cap w L)

/-- Literal weighted outer divisor-sum change on a finite source. -/
def changedParentOuterCountDifference
    (S : Finset ℕ) (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) : ℝ :=
  ∑ m ∈ S, weight m *
    (physicalDivisorSum
        (changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z)
        (changedParentCommonPhysicalRho
          rows4 licensed4 e q chi omega N cap w z L) (N - m) -
      physicalDivisorSum
        (changedParentPhysicalModuli
          rows4 licensed4 e q chi omega N cap w z)
        (changedParentOldPhysicalRho
          rows4 licensed4 e q chi omega N cap w z L) (N - m))

/-- Coprime-normalization part of the exact old/common difference. -/
def changedParentCoprimeError
    (S : Finset ℕ) (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) : ℝ :=
  ∑ d ∈ changedParentPhysicalModuli
      rows4 licensed4 e q chi omega N cap w z,
    (changedParentCommonPhysicalRho
        rows4 licensed4 e q chi omega N cap w z L d -
      changedParentOldPhysicalRho
        rows4 licensed4 e q chi omega N cap w z L d) *
      ((finiteCoprimeMass S weight d - finiteSourceMass S weight) /
        (Nat.totient d : ℝ))

/-- Primitive residue-class part of the exact old/common difference. -/
def changedParentPrimitiveError
    (S : Finset ℕ) (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) : ℝ :=
  ∑ d ∈ changedParentPhysicalModuli
      rows4 licensed4 e q chi omega N cap w z,
    (changedParentCommonPhysicalRho
        rows4 licensed4 e q chi omega N cap w z L d -
      changedParentOldPhysicalRho
        rows4 licensed4 e q chi omega N cap w z L d) *
      finitePrimitiveDiscrepancy S weight N d


/-- Main physical-density change on the common carrier. -/
def changedParentDensityDifference
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) : ℝ :=
  physicalDensitySum
      (changedParentPhysicalModuli
        rows4 licensed4 e q chi omega N cap w z)
      (changedParentCommonPhysicalRho
        rows4 licensed4 e q chi omega N cap w z L) -
    physicalDensitySum
      (changedParentPhysicalModuli
        rows4 licensed4 e q chi omega N cap w z)
      (changedParentOldPhysicalRho
        rows4 licensed4 e q chi omega N cap w z L)

/-- Already established density budget; this excludes the two genuine
finite-distribution discrepancy terms. -/
def changedParentDensityBudget
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) : ℝ :=
  actualSmallDensityEnvelope N cap w L *
    reciprocalTotientDensity
      (changedParentRoughBoundaryModuli
        rows4 licensed4 e q chi omega N cap w z)
      (fun _ => 1)

private theorem outerDifference_generic
    (N : ℕ) (S Q : Finset ℕ) (weight rhoCommon rhoOld : ℕ → ℝ)
    (hSN : ∀ m ∈ S, m ≤ N) :
    (∑ m ∈ S, weight m *
      (physicalDivisorSum Q rhoCommon (N - m) -
        physicalDivisorSum Q rhoOld (N - m))) =
      finiteSourceMass S weight *
        (physicalDensitySum Q rhoCommon - physicalDensitySum Q rhoOld) +
      (∑ d ∈ Q, (rhoCommon d - rhoOld d) *
        ((finiteCoprimeMass S weight d - finiteSourceMass S weight) /
          (Nat.totient d : ℝ))) +
      ∑ d ∈ Q, (rhoCommon d - rhoOld d) *
        finitePrimitiveDiscrepancy S weight N d := by
  have hcommon := sum_weight_mul_physicalDivisorSum_eq_same_rho_main_add_errors
    N S Q weight rhoCommon hSN
  have hold := sum_weight_mul_physicalDivisorSum_eq_same_rho_main_add_errors
    N S Q weight rhoOld hSN
  have houter :
      (∑ m ∈ S, weight m *
        (physicalDivisorSum Q rhoCommon (N - m) -
          physicalDivisorSum Q rhoOld (N - m))) =
        (∑ m ∈ S, weight m * physicalDivisorSum Q rhoCommon (N - m)) -
        ∑ m ∈ S, weight m * physicalDivisorSum Q rhoOld (N - m) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  have hcoprime :
      (∑ d ∈ Q, rhoCommon d *
        ((finiteCoprimeMass S weight d - finiteSourceMass S weight) /
          (Nat.totient d : ℝ))) -
      (∑ d ∈ Q, rhoOld d *
        ((finiteCoprimeMass S weight d - finiteSourceMass S weight) /
          (Nat.totient d : ℝ))) =
      ∑ d ∈ Q, (rhoCommon d - rhoOld d) *
        ((finiteCoprimeMass S weight d - finiteSourceMass S weight) /
          (Nat.totient d : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hprimitive :
      (∑ d ∈ Q, rhoCommon d * finitePrimitiveDiscrepancy S weight N d) -
      (∑ d ∈ Q, rhoOld d * finitePrimitiveDiscrepancy S weight N d) =
      ∑ d ∈ Q, (rhoCommon d - rhoOld d) *
        finitePrimitiveDiscrepancy S weight N d := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [houter, hcommon, hold]
  rw [← hcoprime, ← hprimitive]
  ring

/-- Exact finite PP-predecessor decomposition.  No discrepancy term has
been replaced by an absolute estimate or silently discarded. -/
theorem changedParent_outerCountDifference_eq_main_add_errors
    (S : Finset ℕ) (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ)
    (hSN : ∀ m ∈ S, m ≤ N) :
    changedParentOuterCountDifference S weight rows4 licensed4
        e q chi omega N cap w z L =
      finiteSourceMass S weight *
        changedParentDensityDifference rows4 licensed4
          e q chi omega N cap w z L +
      changedParentCoprimeError S weight rows4 licensed4
        e q chi omega N cap w z L +
      changedParentPrimitiveError S weight rows4 licensed4
        e q chi omega N cap w z L := by
  unfold changedParentOuterCountDifference changedParentDensityDifference
    changedParentCoprimeError changedParentPrimitiveError
  exact outerDifference_generic N S
    (changedParentPhysicalModuli
      rows4 licensed4 e q chi omega N cap w z)
    weight
    (changedParentCommonPhysicalRho
      rows4 licensed4 e q chi omega N cap w z L)
    (changedParentOldPhysicalRho
      rows4 licensed4 e q chi omega N cap w z L) hSN

private theorem abs_main_add_errors_le
    (M D B C P : ℝ) (hD : |D| ≤ B) :
    |M * D + C + P| ≤ |M| * B + |C| + |P| := by
  have hmain : |M| * |D| ≤ |M| * B :=
    mul_le_mul_of_nonneg_left hD (abs_nonneg M)
  calc
    |M * D + C + P| ≤ |M * D + C| + |P| := abs_add_le _ _
    _ ≤ (|M * D| + |C|) + |P| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = (|M| * |D| + |C|) + |P| := by rw [abs_mul]
    _ ≤ (|M| * B + |C|) + |P| :=
      add_le_add (add_le_add hmain le_rfl) le_rfl

/-- The only already-paid part is the main density perturbation.  The two
true distribution terms stay explicit on the right for the analytic PP
supplier and the final reserve ledger. -/
theorem abs_changedParent_outerCountDifference_le_density_add_errors
    (S : Finset ℕ) (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ)
    (hSN : ∀ m ∈ S, m ≤ N) :
    |changedParentOuterCountDifference S weight rows4 licensed4
        e q chi omega N cap w z L| ≤
      |finiteSourceMass S weight| *
        changedParentDensityBudget rows4 licensed4
          e q chi omega N cap w z L +
      |changedParentCoprimeError S weight rows4 licensed4
        e q chi omega N cap w z L| +
      |changedParentPrimitiveError S weight rows4 licensed4
        e q chi omega N cap w z L| := by
  rw [changedParent_outerCountDifference_eq_main_add_errors
    S weight rows4 licensed4 e q chi omega N cap w z L hSN]
  apply abs_main_add_errors_le
  unfold changedParentDensityDifference changedParentDensityBudget
  exact changedParent_physicalDensity_sub_le_boundary_mass
    rows4 licensed4 e q chi omega N cap w z L

end
end ImbalancedChen.P1HistoricalFifthChangedParentDistributionDecomposition
