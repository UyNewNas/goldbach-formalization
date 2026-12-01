import ImbalancedChen.P3BActualOuterIntegerShift
import ImbalancedChen.P3BSmoothOuterCoprime

namespace ImbalancedChen.P3BSmoothOuterUpper

noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators
open ImbalancedChen.Part3
open ImbalancedChen.P4B
open ImbalancedChen.P4BOuterRampRoughness
open ImbalancedChen.P3BSmoothOuter

/-- The actual smooth outer weight replaces the sharp source in the
finite sieve upper bound. The signed coprime correction cancels exactly
for the *same attached* Q and rho, leaving only mass, density and
signed PP, plus the two original finite localization losses.

The signed PP bound and outer mass asymptotic are NOT proved here. -/
theorem RealB_cast_le_actual_smooth_outer_density_add_PP
    {b kappa nu r epsilon width : ℝ} {N : ℕ} (hb : 0 < b) (hb1 : b < 1)
    (hnu : 0 < nu) (hN : 2 ≤ N)
    (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (hepsilonR : epsilon ^ 2 ≤ r)
    (hwidth : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - nu * r)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ)
    (hcap : (N : ℝ) ^ (nu * r) ≤ (cap N : ℝ)) :
    (RealB b N : ℝ) ≤
      (∑ t ∈ labelledPrimeTuples 2 N,
          smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width t) *
        physicalDensitySum
          (attachedUpperModuli nu r epsilon retain cap N)
          (attachedUpperCoefficient nu r epsilon retain cap N) +
      primeProductSignedError 2 N N
        (attachedUpperModuli nu r epsilon retain cap N)
        (attachedUpperCoefficient nu r epsilon retain cap N)
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width) +
      (Nat.ceil ((N : ℝ) ^ (nu * r)) : ℝ) +
      (manuscriptHalfProductCutoff kappa N + 1) := by
  have hNreal : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  have hT : 0 < manuscriptHalfProductCutoff kappa N := by
    unfold manuscriptHalfProductCutoff
    exact mul_pos (by norm_num : (0 : ℝ) < 2) (Real.rpow_pos_of_pos hNreal _)
  have hN1 : (1 : ℝ) < N := by
    exact_mod_cast (show 1 < N by omega)
  have hWV : ∀ t ∈ labelledPrimeTuples 2 N,
      P4BLabelledPairDictionary.W b N
        (manuscriptHalfProductCutoff kappa N) t ≤
        smoothPhysicalPairOuterRamp b N
          (manuscriptHalfProductCutoff kappa N) width t := by
    intro t ht
    exact actual_W_le_smoothPhysicalPairOuterRamp hN1 hT hwidth ht
  have hmajor : ∀ n : ℕ,
      (if Nat.Coprime n (sieveProduct N
            (Nat.ceil ((N : ℝ) ^ (nu * r)))) then (1 : ℝ) else 0) ≤
        physicalDivisorSum
          (attachedUpperModuli nu r epsilon retain cap N)
          (attachedUpperCoefficient nu r epsilon retain cap N) n :=
    attachedUpperCoefficient_majorant hnu hepsilon hepsilonOne hepsilonR retain cap hN hcap
  have hbase :=
    P3BIntegerShift.RealB_cast_le_labelled_outer_density_plus_PP
      (b := b) (T := manuscriptHalfProductCutoff kappa N)
      N (Nat.ceil ((N : ℝ) ^ (nu * r)))
      (attachedUpperModuli nu r epsilon retain cap N)
      (attachedUpperCoefficient nu r epsilon retain cap N)
      (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width)
      hb1 hT.le hWV hmajor
  have hzero :=
    smooth_outer_labelled_coprime_sum_eq_zero
      hb hnu hN hepsilonR hwidth hgap retain cap
  simp only [mul_div_assoc, hzero, add_zero] at hbase
  simpa only [add_zero, zero_add] using hbase

end

end ImbalancedChen.P3BSmoothOuterUpper

