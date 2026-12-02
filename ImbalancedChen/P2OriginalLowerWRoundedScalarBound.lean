import ImbalancedChen.P2OriginalLowerWRoundedCollisionFiber
import ImbalancedChen.ActualRoughVectorEndpointBudget
import ImbalancedChen.P2LowerCanonicalRetainedTrace

/-!
The original W external scalar has a bound fixed by the common presieve
exponent. Its actual word multiplicity remains in the denominator, and
the three actual group ranks remain in the numerator.

The retained owner supplies the rank bound through its original Dwell
support and rough carrier. The same rounded allocation supplies the
permutation of the original labels. Thus the final bound depends only
on epsilon, before choosing N, the cell, or its local capacities.

Target build and dependency evidence are recorded separately.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedScalarBound

noncomputable section

open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label «universe»)
open P2LowerCanonicalRetainedTrace (canonical_subword_of_universe)
open P5OriginalStartsCommonBetaCount (ordinaryNu rootLevel commonCap commonPresieve)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open P2OriginalLowerWRoundedCollisionFiber (scalar)
open Part3.ActualWFineWordAdapter (flatten)

/-- A fixed epsilon gives a fixed scalar budget, independent of N and of
every rounded label word and local capacity. -/
def uniformScalarBound (epsilon : ℝ) : ℝ :=
  ((actualRoughVectorRankBound (ordinaryNu * epsilon ^ 2)).factorial : ℝ) ^ 3

theorem uniformScalarBound_nonneg (epsilon : ℝ) : 0 ≤ uniformScalarBound epsilon := by
  unfold uniformScalarBound
  positivity

/-- The denominator is the literal original word multiplicity. Empty
words and empty groups require no separate normalization convention. -/
theorem actualPrimeFineWordMultiplicity_one_le (word : List ℕ) :
    1 ≤ actualPrimeFineWordMultiplicity word := by
  change 0 < actualPrimeFineWordMultiplicity word
  unfold actualPrimeFineWordMultiplicity
  exact Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

theorem scalar_nonneg (N : ℕ) (tau A B C : ℝ) (d : ℕ) :
    0 ≤ scalar N tau A B C d := by
  unfold scalar
  positivity

/-- The actual rounded permutation preserves the full number of original
label occurrences, including repeated labels. -/
theorem original_rounded_W_group_lengths_le {N d R : ℕ} (tau A B C : ℝ)
    (hlen : d.primeFactorsList.length ≤ R)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm
      ((label N tau d).map Int.toNat)) :
    let g := roundedWBins N tau A B C d
    g.left.length ≤ R ∧ g.middle.length ≤ R ∧ g.right.length ≤ R := by
  have hsum := hperm.length_eq
  simp only [flatten, label, List.length_append, List.length_map,
    List.length_reverse] at hsum
  dsimp only
  omega

/-- A true rank bound pays for the exact original external scalar; no
one-bound is imposed on that scalar. -/
theorem original_rounded_W_scalar_le_of_rank {N d R : ℕ} (tau A B C : ℝ)
    (hlen : d.primeFactorsList.length ≤ R)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm
      ((label N tau d).map Int.toNat)) :
    scalar N tau A B C d ≤ (R.factorial : ℝ) ^ 3 := by
  let g := roundedWBins N tau A B C d
  obtain ⟨hl, hm, hr⟩ := original_rounded_W_group_lengths_le tau A B C hlen hperm
  have hlf : (g.left.length.factorial : ℝ) ≤ (R.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hl
  have hmf : (g.middle.length.factorial : ℝ) ≤ (R.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hm
  have hrf : (g.right.length.factorial : ℝ) ≤ (R.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hr
  have hmult : (1 : ℝ) ≤
      (actualPrimeFineWordMultiplicity ((label N tau d).map Int.toNat) : ℝ) := by
    exact_mod_cast actualPrimeFineWordMultiplicity_one_le ((label N tau d).map Int.toNat)
  have hinv : 1 /
      (actualPrimeFineWordMultiplicity ((label N tau d).map Int.toNat) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hmult)).mpr
    simpa only [one_mul] using hmult
  have h1 := mul_le_mul hinv hlf (Nat.cast_nonneg _) zero_le_one
  have h2 := mul_le_mul h1 hmf (Nat.cast_nonneg _)
    (mul_nonneg zero_le_one (Nat.cast_nonneg _))
  have h3 := mul_le_mul h2 hrf (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  calc
    scalar N tau A B C d ≤
        1 * (R.factorial : ℝ) * (R.factorial : ℝ) * (R.factorial : ℝ) := h3
    _ = (R.factorial : ℝ) ^ 3 := by ring

/-- The rank bound is furnished by the actual common rough carrier and
the original physical Dwell support, including the empty prime word. -/
theorem actual_rough_Dwell_rank_bound {N d : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z lam : ℝ) (hepsilon : 0 < epsilon) (hlevel : lam ≤ 5 / 8)
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hphysical : actualDwellSupport ((N : ℝ) ^ lam) d.primeFactorsList.reverse) :
    d.primeFactorsList.length ≤ actualRoughVectorRankBound (ordinaryNu * epsilon ^ 2) := by
  by_cases hnil : d.primeFactorsList.reverse = []
  · have hzero : d.primeFactorsList.length = 0 := by
      simpa only [List.length_reverse, List.length_nil] using congrArg List.length hnil
    rw [hzero]
    exact Nat.zero_le _
  · have hsplit : 0 < ordinaryNu * epsilon ^ 2 :=
      mul_pos (by norm_num [ordinaryNu]) (sq_pos_of_pos hepsilon)
    have hwPower : commonPresieve epsilon N = (N : ℝ) ^ (ordinaryNu * epsilon ^ 2) := by
      unfold commonPresieve rootLevel
      rw [Real.rpow_mul (Nat.cast_nonneg N)]
    obtain ⟨hsub, _⟩ := canonical_subword_of_universe N (commonCap N)
      (commonPresieve epsilon N) z hd
    have hrough (p : ℕ) (hp : p ∈ d.primeFactorsList.reverse) :
        (N : ℝ) ^ (ordinaryNu * epsilon ^ 2) ≤ p := by
      rw [← hwPower]
      exact mem_roughPrimeUniverse_lower (hsub.subset hp)
    have hpositive : ∀ p ∈ d.primeFactorsList.reverse, 0 < p :=
      fun p hp => (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp)).pos
    simpa only [List.length_reverse] using actualRoughPrimeVector_length_le
      hN hsplit hlevel d.primeFactorsList.reverse hnil hpositive hrough hphysical

/-- The original scalar is paid by a constant fixed before N. These
premises are the actual owner carrier, physical support, and allocation
permutation; there is no independent scalar-bound hypothesis. -/
theorem original_rounded_W_abs_scalar_le {N d : ℕ} (hN : 1 < (N : ℝ))
    (epsilon z tau A B C lam : ℝ) (hepsilon : 0 < epsilon) (hlevel : lam ≤ 5 / 8)
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z)
    (hphysical : actualDwellSupport ((N : ℝ) ^ lam) d.primeFactorsList.reverse)
    (hperm : (flatten (roundedWBins N tau A B C d)).Perm
      ((label N tau d).map Int.toNat)) :
    |scalar N tau A B C d| ≤ uniformScalarBound epsilon := by
  rw [abs_of_nonneg (scalar_nonneg N tau A B C d)]
  exact original_rounded_W_scalar_le_of_rank tau A B C
    (actual_rough_Dwell_rank_bound hN epsilon z lam hepsilon hlevel hd hphysical) hperm

end

end ImbalancedChen.P2OriginalLowerWRoundedScalarBound
