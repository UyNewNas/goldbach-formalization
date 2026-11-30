import ImbalancedChen.P1HistoricalFifthChangedParentRoughSupport
import ImbalancedChen.UpperCoefficientPerturbation
import ImbalancedChen.ActualSmallRosserDensity

/-!
P1.5 physical-density perturbation generated only by the changed fourth parent.

Both coefficients use the identical actual small Rosser support, the identical
lower/upper small weights, and the identical rough carrier `[w,z)`.  The only
change is the old-vs-common inherited fourth seed inside the fifth policy.
The resulting physical density change is charged by the reciprocal-totient
mass of the explicit changed-parent boundary moduli.

This is a finite density perturbation theorem.  It is not the manuscript's PP
mean estimate, numerical saving certificate, or either final reserve.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentDensityPerturbation
noncomputable section

open scoped Classical BigOperators
open ImbalancedChen.P1HistoricalFifthChangedParentRoughSupport
open ImbalancedChen.P1HistoricalFifthChangedParentCoefficientSupport
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- Real old-seed rough coefficient on the common `[w,z)` carrier. -/
def changedParentOldRoughCoefficient
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (d : ℕ) : ℝ :=
  (firstExitRetainedCoefficient
    (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ))
    (roughPrimeUniverse N cap w z) d : ℝ)

/-- Real common-seed rough coefficient on the same carrier. -/
def changedParentCommonRoughCoefficient
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (d : ℕ) : ℝ :=
  (firstExitRetainedCoefficient
    (ImbalancedChen.P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
    (roughPrimeUniverse N cap w z) d : ℝ)

theorem common_sub_oldRoughCoefficient_eq_changedParentDifference
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (d : ℕ) :
    changedParentCommonRoughCoefficient
        rows4 licensed4 e q chi omega N cap w z d -
      changedParentOldRoughCoefficient
        rows4 licensed4 e q chi omega N cap w z d =
      (changedParentRoughCoefficientDifference
        rows4 licensed4 e q chi omega N cap w z d : ℝ) := by
  unfold changedParentCommonRoughCoefficient changedParentOldRoughCoefficient
    changedParentRoughCoefficientDifference p1PolicyCoefficientDifference
  rw [Int.cast_sub]

/-- Exact reciprocal-totient coefficient error on the full union is already
supported on the changed-parent boundary filter. -/
theorem changedParent_union_absDifference_eq_boundary
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) :
    reciprocalTotientDensity
        (changedParentRoughUnionModuli
          rows4 licensed4 e q chi omega N cap w z)
        (fun d => |changedParentCommonRoughCoefficient
            rows4 licensed4 e q chi omega N cap w z d -
          changedParentOldRoughCoefficient
            rows4 licensed4 e q chi omega N cap w z d|) =
      reciprocalTotientDensity
        (changedParentRoughBoundaryModuli
          rows4 licensed4 e q chi omega N cap w z)
        (fun d => |changedParentCommonRoughCoefficient
            rows4 licensed4 e q chi omega N cap w z d -
          changedParentOldRoughCoefficient
            rows4 licensed4 e q chi omega N cap w z d|) := by
  unfold reciprocalTotientDensity
  symm
  apply Finset.sum_subset
    (changedParentRoughBoundaryModuli_subset_union
      rows4 licensed4 e q chi omega N cap w z)
  intro d _hdUnion hnotBoundary
  have hz : changedParentRoughCoefficientDifference
      rows4 licensed4 e q chi omega N cap w z d = 0 := by
    by_contra hne
    exact hnotBoundary (changedParentRoughDifference_mem_boundaryModuli
      rows4 licensed4 e q chi omega N cap w z d hne)
  change |changedParentCommonRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z d -
    changedParentOldRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z d| /
      (Nat.totient d : ℝ) = 0
  rw [common_sub_oldRoughCoefficient_eq_changedParentDifference, hz,
    Int.cast_zero, abs_zero, zero_div]

/-- Unit Möbius size bounds the coefficient error density by the bare
reciprocal-totient mass of changed-parent boundary moduli. -/
theorem changedParent_absDifferenceDensity_le_boundaryMass
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) :
    reciprocalTotientDensity
        (changedParentRoughUnionModuli
          rows4 licensed4 e q chi omega N cap w z)
        (fun d => |changedParentCommonRoughCoefficient
            rows4 licensed4 e q chi omega N cap w z d -
          changedParentOldRoughCoefficient
            rows4 licensed4 e q chi omega N cap w z d|) ≤
      reciprocalTotientDensity
        (changedParentRoughBoundaryModuli
          rows4 licensed4 e q chi omega N cap w z)
        (fun _ => 1) := by
  rw [changedParent_union_absDifference_eq_boundary]
  unfold reciprocalTotientDensity
  apply Finset.sum_le_sum
  intro d hd
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change |changedParentCommonRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z d -
    changedParentOldRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z d| ≤ 1
  rw [common_sub_oldRoughCoefficient_eq_changedParentDifference]
  exact_mod_cast changedParentRoughCoefficientDifference_abs_le_one
    rows4 licensed4 e q chi omega N cap w z d

/-- Common absolute envelope of the two actual small Rosser densities. -/
def actualSmallDensityEnvelope (N cap : ℕ) (w L : ℝ) : ℝ :=
  max |actualSmallRosserMinusDensity N cap w L|
    |actualSmallRosserPlusDensity N cap w L|

theorem actualSmallMinusDensity_abs_le_envelope
    (N cap : ℕ) (w L : ℝ) :
    |reciprocalTotientDensity (actualSmallRosserSupport N cap w)
      (actualSmallRosserMinus N cap w L)| ≤
      actualSmallDensityEnvelope N cap w L := by
  simpa only [actualSmallRosserMinusDensity, actualSmallDensityEnvelope] using
    (le_max_left |actualSmallRosserMinusDensity N cap w L|
      |actualSmallRosserPlusDensity N cap w L|)

theorem actualSmallPlusDensity_abs_le_envelope
    (N cap : ℕ) (w L : ℝ) :
    |reciprocalTotientDensity (actualSmallRosserSupport N cap w)
      (actualSmallRosserPlus N cap w L)| ≤
      actualSmallDensityEnvelope N cap w L := by
  simpa only [actualSmallRosserPlusDensity, actualSmallDensityEnvelope] using
    (le_max_right |actualSmallRosserMinusDensity N cap w L|
      |actualSmallRosserPlusDensity N cap w L|)

theorem actualSmallDensityEnvelope_nonneg
    (N cap : ℕ) (w L : ℝ) :
    0 ≤ actualSmallDensityEnvelope N cap w L :=
  (abs_nonneg _).trans (le_max_left _ _)

/-- The actual physical-density change caused by the fifth changed-parent
step is paid only on changed-parent boundary moduli.  Both sides use the same
literal small Rosser weights and the same small/rough physical carrier. -/
theorem changedParent_physicalDensity_sub_le_boundary_mass
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ) :
    |physicalDensitySum
        (smallRoughModuli (actualSmallRosserSupport N cap w)
          (changedParentRoughUnionModuli
            rows4 licensed4 e q chi omega N cap w z))
        (smallRoughRho (actualSmallRosserSupport N cap w)
          (changedParentRoughUnionModuli
            rows4 licensed4 e q chi omega N cap w z)
          (changedParentCommonRoughCoefficient
            rows4 licensed4 e q chi omega N cap w z)
          (actualSmallRosserMinus N cap w L)
          (actualSmallRosserPlus N cap w L)) -
      physicalDensitySum
        (smallRoughModuli (actualSmallRosserSupport N cap w)
          (changedParentRoughUnionModuli
            rows4 licensed4 e q chi omega N cap w z))
        (smallRoughRho (actualSmallRosserSupport N cap w)
          (changedParentRoughUnionModuli
            rows4 licensed4 e q chi omega N cap w z)
          (changedParentOldRoughCoefficient
            rows4 licensed4 e q chi omega N cap w z)
          (actualSmallRosserMinus N cap w L)
          (actualSmallRosserPlus N cap w L))| ≤
      actualSmallDensityEnvelope N cap w L *
        reciprocalTotientDensity
          (changedParentRoughBoundaryModuli
            rows4 licensed4 e q chi omega N cap w z)
          (fun _ => 1) := by
  have hphysical := abs_physicalDensitySum_smallRoughRho_sub_le
    (fun d hd => actualSmallRosserSupport_smallPrimeSupportedAt N cap w hd)
    (fun d hd => changedParentRoughUnionModuli_roughPrimeSupportedAt
      rows4 licensed4 e q chi omega N cap w z hd)
    (changedParentCommonRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z)
    (changedParentOldRoughCoefficient
      rows4 licensed4 e q chi omega N cap w z)
    (actualSmallRosserMinus N cap w L)
    (actualSmallRosserPlus N cap w L)
    (actualSmallMinusDensity_abs_le_envelope N cap w L)
    (actualSmallPlusDensity_abs_le_envelope N cap w L)
  exact hphysical.trans
    (mul_le_mul_of_nonneg_left
      (changedParent_absDifferenceDensity_le_boundaryMass
        rows4 licensed4 e q chi omega N cap w z)
      (actualSmallDensityEnvelope_nonneg N cap w L))

end
end ImbalancedChen.P1HistoricalFifthChangedParentDensityPerturbation
