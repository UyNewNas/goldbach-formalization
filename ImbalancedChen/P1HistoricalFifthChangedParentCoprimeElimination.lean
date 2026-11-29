import ImbalancedChen.P1HistoricalFifthChangedParentDistributionDecomposition
import ImbalancedChen.P4BCutoffRounding
import ImbalancedChen.P4BOuterCoprimeElimination

/-!
P1.5 exact elimination of the changed-parent outer coprime-normalization term.

SOURCE CANDIDATE / NOT YET COMPILED OR KERNEL ACCEPTED.

The changed-parent common and old physical coefficients use the same actual
small Rosser support and the same genuine rough interval `[w,z)`.  Every
physical modulus therefore divides the literal sieve product at `ceil z`.
For the actual real half-product source, the manuscript cutoff inequality
supplies the exact natural floor-successor buffer, so every source point is
coprime to every displayed modulus.  The coprime-normalization term then
vanishes identically, including for signed coefficient differences.

No PP mean estimate, numerical saving, or reserve is introduced here.  The
primitive residue-class discrepancy remains explicit.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentCoprimeElimination
noncomputable section

open scoped Classical BigOperators
open ImbalancedChen.P1HistoricalFifthChangedParentCoefficientSupport
open ImbalancedChen.P1HistoricalFifthChangedParentRoughSupport
open ImbalancedChen.P1HistoricalFifthChangedParentDistributionDecomposition
open ImbalancedChen.P1HistoricalFifthCommonSourceData
open ImbalancedChen.P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

/-- Every changed-parent rough modulus divides the actual strict-cutoff sieve
product.  This uses the literal `[w,z)` carrier and does not enlarge it to an
all-primes-below-`z` surrogate. -/
theorem changedParentRoughUnionModuli_dvd_sieveProduct_ceil
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) {d : ℕ}
    (hd : d ∈ changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z) :
    d ∣ sieveProduct N (Nat.ceil z) := by
  apply (squarefree_dvd_iff_primeFactors_dvd
    (changedParentRoughUnionModuli_squarefree
      rows4 licensed4 e q chi omega N cap w z hd)).mpr
  intro p hp
  have hcarrier : p ∈ roughPrimeUniverse N cap w z :=
    p1_policyUnionModuli_primeFactors_mem _ _ _
      (roughPrimeUniverse_nodup N cap w z)
      (fun _ hprime => mem_roughPrimeUniverse_prime hprime) hd hp
  have hmem : p ∈ sievePrimes N (Nat.ceil z) := by
    apply mem_sievePrimes.mpr
    exact ⟨Nat.lt_ceil.mpr (mem_roughPrimeUniverse_upper hcarrier),
      mem_roughPrimeUniverse_prime hcarrier,
      mem_roughPrimeUniverse_not_dvd hcarrier⟩
  exact Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem

/-- Every displayed small-times-rough physical modulus divides that same sieve
product.  Coprimality at the small/rough wall prevents a duplicated prime. -/
theorem changedParentPhysicalModuli_dvd_sieveProduct_ceil
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (hwz : w ≤ z) {d : ℕ}
    (hd : d ∈ changedParentPhysicalModuli
      rows4 licensed4 e q chi omega N cap w z) :
    d ∣ sieveProduct N (Nat.ceil z) := by
  change d ∈ smallRoughModuli (actualSmallRosserSupport N cap w)
    (changedParentRoughUnionModuli
      rows4 licensed4 e q chi omega N cap w z) at hd
  rcases Finset.mem_image.mp hd with ⟨⟨a, c⟩, hac, rfl⟩
  obtain ⟨ha, hc⟩ := Finset.mem_product.mp hac
  exact (smallPrimeSupportedAt_coprime_roughPrimeSupportedAt
    (actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha)
    (changedParentRoughUnionModuli_roughPrimeSupportedAt
      rows4 licensed4 e q chi omega N cap w z hc)).mul_dvd_of_dvd_of_dvd
    (actualSmallRosserSupport_dvd_sieveProduct_ceil N cap w z hwz ha)
    (changedParentRoughUnionModuli_dvd_sieveProduct_ceil
      rows4 licensed4 e q chi omega N cap w z hc)

/-- On the actual real half-product outer source, the coprime-normalization
part of the changed-parent difference is exactly zero.  The weak real gate is
translated to the precise natural floor-successor buffer; no stronger casted
ceiling inequality is assumed. -/
theorem changedParentCoprimeError_realHalfProductSource_eq_zero
    {b T : ℝ} (hb : 0 < b) (hT : 0 < T)
    (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ)
    (hwz : w ≤ z) (hzT : z ≤ T ^ (b / (1 + b))) :
    changedParentCoprimeError (realHalfProductSource b N T) weight
      rows4 licensed4 e q chi omega N cap w z L = 0 := by
  unfold changedParentCoprimeError
  apply ImbalancedChen.P4BOuterCoprimeElimination.
    signed_coprime_sum_eq_zero_of_active_weight_support
  intro d hd _hdifference m hm _hweight
  have hbuffer : Nat.ceil z ≤
      Nat.floor (T ^ (b / (1 + b))) + 1 :=
    ImbalancedChen.P4BCutoffRounding.ceil_le_floor_add_one_of_le
      (Real.rpow_nonneg hT.le _) hzT
  exact ImbalancedChen.P4BCutoffRounding.source_coprime_of_buffer
    hb hT hbuffer hm
    (changedParentPhysicalModuli_dvd_sieveProduct_ceil
      rows4 licensed4 e q chi omega N cap w z hwz hd)

/-- After exact coprime elimination, the finite outer count difference consists
only of the already controlled density change and the genuine primitive
residue-class discrepancy. -/
theorem changedParent_outerCountDifference_realHalfProductSource_eq_main_add_primitive
    {b T : ℝ} (hb : 0 < b) (hT : 0 < T)
    (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ)
    (hwz : w ≤ z) (hzT : z ≤ T ^ (b / (1 + b))) :
    changedParentOuterCountDifference (realHalfProductSource b N T) weight
        rows4 licensed4 e q chi omega N cap w z L =
      finiteSourceMass (realHalfProductSource b N T) weight *
        changedParentDensityDifference rows4 licensed4
          e q chi omega N cap w z L +
      changedParentPrimitiveError (realHalfProductSource b N T) weight
        rows4 licensed4 e q chi omega N cap w z L := by
  have hSN : ∀ m ∈ realHalfProductSource b N T, m ≤ N :=
    fun m hm => (mem_realHalfProductSource.mp hm).1
  have h := changedParent_outerCountDifference_eq_main_add_errors
    (realHalfProductSource b N T) weight rows4 licensed4
    e q chi omega N cap w z L hSN
  rw [changedParentCoprimeError_realHalfProductSource_eq_zero
    hb hT weight rows4 licensed4 e q chi omega N cap w z L hwz hzT] at h
  simpa only [add_zero] using h

/-- Absolute form with no coprime term.  The primitive discrepancy remains a
visible obligation for the manuscript PP supplier. -/
theorem abs_changedParent_outerCountDifference_realHalfProductSource_le_density_add_primitive
    {b T : ℝ} (hb : 0 < b) (hT : 0 < T)
    (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z L : ℝ)
    (hwz : w ≤ z) (hzT : z ≤ T ^ (b / (1 + b))) :
    |changedParentOuterCountDifference (realHalfProductSource b N T) weight
        rows4 licensed4 e q chi omega N cap w z L| ≤
      |finiteSourceMass (realHalfProductSource b N T) weight| *
        changedParentDensityBudget rows4 licensed4
          e q chi omega N cap w z L +
      |changedParentPrimitiveError (realHalfProductSource b N T) weight
        rows4 licensed4 e q chi omega N cap w z L| := by
  have hSN : ∀ m ∈ realHalfProductSource b N T, m ≤ N :=
    fun m hm => (mem_realHalfProductSource.mp hm).1
  have h := abs_changedParent_outerCountDifference_le_density_add_errors
    (realHalfProductSource b N T) weight rows4 licensed4
    e q chi omega N cap w z L hSN
  rw [changedParentCoprimeError_realHalfProductSource_eq_zero
    hb hT weight rows4 licensed4 e q chi omega N cap w z L hwz hzT] at h
  simpa only [abs_zero, add_zero] using h

end
end ImbalancedChen.P1HistoricalFifthChangedParentCoprimeElimination
