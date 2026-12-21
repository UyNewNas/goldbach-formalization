import ImbalancedChen.P5OriginalStartsCommonBetaCount
import ImbalancedChen.UniformPrimeTail
import AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ImbalancedChen

open Filter
open scoped BigOperators

noncomputable section

/-- The grouped original lower starts consume total-pi error. Recenter the
same literal compiler coefficient, with its modulus-prime atom subtracted
and without another removal of the centre primes. -/
theorem s1_totalPiError_eq_primitive_sub
    (N : ℕ) (S : Finset ℕ) (rho : ℕ → ℝ) :
    P5OriginalSharpPrime.totalPiError N S rho =
      (∑ q ∈ S, rho q *
        finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q) -
      ∑ q ∈ S, rho q * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ)) := by
  rw [P5OriginalSharpPrime.totalPiError, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have hAP : finiteCongruenceMass (chenPrimePrefix N) (fun _ => 1) N q =
      chenPrimeAPCount N N q := by
    simp [finiteCongruenceMass, chenPrimeAPCount]
  rw [finitePrimitiveDiscrepancy, hAP, chenPrimePrefix_coprime_mass]
  ring

/-- The existing positive correction budget safely majorizes the single
modulus-prime correction needed above. The sign of rho is unrestricted. -/
theorem s1_totalPiError_ge_primitive_sub_correctionCost
    (N : ℕ) (S : Finset ℕ) (rho : ℕ → ℝ)
    (hRho : ∀ q ∈ S, |rho q| ≤ 1) :
    (∑ q ∈ S, rho q *
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q) -
      chenInitialCorrectionCost N S ≤ P5OriginalSharpPrime.totalPiError N S rho := by
  have hsum : (∑ q ∈ S, rho q *
      (chenPrimeDivisorCount N q / (Nat.totient q : ℝ))) ≤
      chenInitialCorrectionCost N S := by
    unfold chenInitialCorrectionCost
    apply Finset.sum_le_sum
    intro q hq
    have hd : 0 ≤ chenPrimeDivisorCount N q / (Nat.totient q : ℝ) :=
      div_nonneg (chenPrimeDivisorCount_nonneg N q) (Nat.cast_nonneg _)
    have hq' : rho q ≤ 1 := (le_abs_self (rho q)).trans (hRho q hq)
    calc
      _ ≤ 1 * (chenPrimeDivisorCount N q / (Nat.totient q : ℝ)) :=
        mul_le_mul_of_nonneg_right hq' hd
      _ = chenPrimeDivisorCount N q / (Nat.totient q : ℝ) := one_mul _
      _ ≤ (chenPrimeDivisorCount N N + chenPrimeDivisorCount N q) /
          (Nat.totient q : ℝ) :=
        div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (chenPrimeDivisorCount_nonneg N N))
          (Nat.cast_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right (chenCentrePrimeAPCount_nonneg N N q)
  rw [s1_totalPiError_eq_primitive_sub]
  exact sub_le_sub_left hsum _

open P5OriginalStartsOneSidedCentre P5OriginalStartsCommonBetaCount

/-- Remove just zero coefficient cells, not any physical prime or modulus. -/
def s1StartActive (N cap : ℕ) (w z tau L : ℝ) (r : List ℕ → Bool) : Finset ℕ := by
  classical
  exact (P2LowerFiniteCellBetaCompiler.support N cap w z).filter
    (fun q => P2LowerFiniteCellBetaCompiler.rho r N cap w z tau L q ≠ 0)

def s1StartPrimitive (N cap : ℕ) (w z tau L : ℝ) (r : List ℕ → Bool) : ℝ :=
  ∑ q ∈ s1StartActive N cap w z tau L r,
    P2LowerFiniteCellBetaCompiler.rho r N cap w z tau L q *
      finitePrimitiveDiscrepancy (chenPrimePrefix N) (fun _ => 1) N q

theorem s1_compiledSharpError_ge_primitive_sub_activeCost
    (N cap : ℕ) (w z tau L : ℝ) (r : List ℕ → Bool) :
    s1StartPrimitive N cap w z tau L r -
      chenInitialCorrectionCost N (s1StartActive N cap w z tau L r) ≤
        compiledSharpError N cap w z tau L r := by
  classical
  let rho := P2LowerFiniteCellBetaCompiler.rho r N cap w z tau L
  have heq :
      P5OriginalSharpPrime.totalPiError N (s1StartActive N cap w z tau L r) rho =
        compiledSharpError N cap w z tau L r := by
    unfold s1StartActive compiledSharpError P5OriginalSharpPrime.totalPiError
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    change (if rho q ≠ 0 then rho q * _ else 0) = rho q * _
    by_cases h : rho q = 0 <;> simp [h]
  rw [← heq]
  exact s1_totalPiError_ge_primitive_sub_correctionCost N _ rho
    (fun q _ => P2LowerFiniteCellBetaCompiler.rho_abs_le_one r N cap w z tau L q)

/-- The exact two physical coefficients, on the original actual start
supports, go from primitive PP to the 3+1 group. The two centre-prime
corrections are paid by their already checked original grouped supplier.
Only active moduli are subject to the sublinear envelope. -/
theorem eventually_s1_groupedStarts_primitive_count
    (theta delta : ℝ) (hθ0 : 0 ≤ theta) (hθ1 : theta < 1) (hd : 0 < delta) :
    ∀ᶠ N : ℕ in atTop, ∀ (cap Q : ℕ) (w tau L : ℝ) (ra rh : List ℕ → Bool),
      Even N → 1 < L → w ≤ L → w ≤ cutoffA N → w ≤ cutoffH N →
      cutoffA N ≤ (cap : ℝ) → cutoffH N ≤ (cap : ℝ) →
      (Q : ℝ) ≤ (N : ℝ) ^ theta →
      s1StartActive N cap w (cutoffA N) tau L ra ⊆ Finset.Icc 1 Q →
      s1StartActive N cap w (cutoffH N) tau L rh ⊆ Finset.Icc 1 Q →
      ((chenPrimePrefix N).card : ℝ) *
        (3 * compiledDensity N cap w (cutoffA N) tau L ra +
          compiledDensity N cap w (cutoffH N) tau L rh) +
        3 * s1StartPrimitive N cap w (cutoffA N) tau L ra +
          s1StartPrimitive N cap w (cutoffH N) tau L rh -
        delta * singularNormalization N ≤ 3 * currentChenUpsilon1 N + currentChenUpsilon2 N := by
  have hp : 0 < delta / 8 := by linarith
  have hhalf : 0 < delta / 2 := by linarith
  filter_upwards
    [P5S1OriginalLower.eventually_correctionCost_le_normalized theta (delta / 8) hθ0 hθ1 hp,
      eventually_actual_grouped_starts_total_pi_lower_paid (delta / 2) hhalf]
    with N hCost hTotal
  intro cap Q w tau L ra rh hEven hL hwL hwA hwH haCap hhCap hQ hAa hAh
  have hA := s1_compiledSharpError_ge_primitive_sub_activeCost N cap w (cutoffA N) tau L ra
  have hH := s1_compiledSharpError_ge_primitive_sub_activeCost N cap w (cutoffH N) tau L rh
  have hCa := hCost Q _ hQ hAa
  have hCh := hCost Q _ hQ hAh
  have hOut := hTotal cap w tau L ra rh hEven hL hwL hwA hwH haCap hhCap
  change ((chenPrimePrefix N).card : ℝ) *
        (3 * compiledDensity N cap w (cutoffA N) tau L ra +
          compiledDensity N cap w (cutoffH N) tau L rh) +
        3 * compiledSharpError N cap w (cutoffA N) tau L ra +
          compiledSharpError N cap w (cutoffH N) tau L rh -
        (delta / 2) * singularNormalization N ≤ _ at hOut
  nlinarith only [hA, hH, hCa, hCh, hOut]

private theorem s1_prefix_relative (e : ℝ) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop,
      |((chenPrimePrefix N).card : ℝ) - (N : ℝ) / Real.log (N : ℝ)| ≤
        e * ((N : ℝ) / Real.log (N : ℝ)) := by
  obtain ⟨X, _, hX⟩ := exists_primeCounting_real_relative_error_threshold_of_real_pnt
    AnalyticNumberTheory.PrimeDistribution.primeCounting_asymptotic_real e he
  filter_upwards [eventually_ge_atTop (Nat.ceil X)] with N hNX
  have hπ := (hX N ((Nat.le_ceil X).trans (by exact_mod_cast hNX))).2
  have hpref : chenPrimePrefix N = Nat.primesLE N := by
    ext p
    rw [mem_chenPrimePrefix, Nat.mem_primesLE]
  rw [hpref, Nat.primesLE_card_eq_primeCounting]
  simpa only [Nat.floor_natCast] using hπ

/-- Normalize the actual true grouped start count, after honest fixed
pre-N source choices. hSource carries only the raw-derived physical
density, primitive PP for the exact same physical coefficient, and
active support. Neither a prime-count inequality nor a Chen weight
mean is an input. -/
theorem eventually_s1_groupedStarts_of_same_compiler
    {g : ℝ} (hg : 0 < g)
    (hSource : ∀ d : ℝ, 0 < d →
      ∃ eps tau : ℝ, 0 < eps ∧ eps < 1 / 8 ∧
        ∃ ra rh : ℕ → List ℕ → Bool,
          ∀ᶠ N : ℕ in atTop, Even N →
            let cap := commonCap N
            let w := commonPresieve eps N
            let L := commonBetaLevel eps N
            ((g - d) * (singularSeries N / Real.log (N : ℝ)) ≤
              3 * compiledDensity N cap w (cutoffA N) tau L (ra N) +
                compiledDensity N cap w (cutoffH N) tau L (rh N)) ∧
            (-d * singularNormalization N ≤
              3 * s1StartPrimitive N cap w (cutoffA N) tau L (ra N) +
                s1StartPrimitive N cap w (cutoffH N) tau L (rh N)) ∧
            ∃ Q : ℕ, (Q : ℝ) ≤ (N : ℝ) ^ (299 / 500 : ℝ) ∧
              s1StartActive N cap w (cutoffA N) tau L (ra N) ⊆ Finset.Icc 1 Q ∧
              s1StartActive N cap w (cutoffH N) tau L (rh N) ⊆ Finset.Icc 1 Q) :
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, Even N →
      (g - e) * singularNormalization N ≤ 3 * currentChenUpsilon1 N + currentChenUpsilon2 N := by
  intro e he
  let d := min (g / 2) (e / 8)
  let r := min (1 : ℝ) (e / (8 * g))
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hd8 : d ≤ e / 8 := min_le_right _ _
  have hdg : 0 ≤ g - d := by
    have hx : d ≤ g / 2 := min_le_left _ _
    linarith
  have hr : 0 < r := lt_min zero_lt_one (div_pos he (by positivity))
  have hrg : r * g ≤ e / 8 := by
    have hx : r ≤ e / (8 * g) := min_le_right _ _
    have hb := (le_div_iff₀ (by positivity : 0 < 8 * g)).mp hx
    linarith only [hb]
  obtain ⟨eps, tau, heps, heps8, ra, rh, hSrc⟩ := hSource d hd
  filter_upwards [hSrc, s1_prefix_relative r hr, eventually_ge_atTop (2 : ℕ),
    eventually_s1_groupedStarts_primitive_count (299 / 500) d
      (by norm_num) (by norm_num) hd] with N hS hPi hN hCount
  intro hEven
  obtain ⟨hDensity, hPP, Q, hQ, hAa, hAh⟩ := hS hEven
  obtain ⟨hL, hwL, hwA, hwH, haCap, hhCap⟩ := original_common_gates heps heps8 hN
  have hAct := hCount (commonCap N) Q (commonPresieve eps N) tau
    (commonBetaLevel eps N) (ra N) (rh N) hEven hL hwL hwA hwH haCap hhCap hQ hAa hAh
  let p := ((chenPrimePrefix N).card : ℝ)
  let m := (N : ℝ) / Real.log (N : ℝ)
  let s := singularSeries N / Real.log (N : ℝ)
  let H := singularNormalization N
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hs : 0 ≤ s := div_nonneg (singularSeries_pos N).le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  have hms : m * s = H := by
    simp only [m, s, H, singularNormalization, div_eq_mul_inv, pow_two, mul_inv_rev]
    ring
  have hH : 0 ≤ H := by
    unfold H singularNormalization
    exact div_nonneg (mul_nonneg (singularSeries_pos N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  have hpLo : (1 - r) * m ≤ p := by
    have hπ := (abs_le.mp hPi).1
    change -(r * m) ≤ p - m at hπ
    linarith only [hπ]
  have hpS : (1 - r) * H ≤ p * s := by
    have h := mul_le_mul_of_nonneg_right hpLo hs
    rwa [mul_assoc, hms] at h
  have hCoeff : g - d - r * g ≤ (1 - r) * (g - d) := by
    nlinarith only [mul_nonneg hr.le hd.le]
  have hD : (g - d - r * g) * H ≤
      p * (3 * compiledDensity N (commonCap N) (commonPresieve eps N) (cutoffA N) tau
        (commonBetaLevel eps N) (ra N) +
        compiledDensity N (commonCap N) (commonPresieve eps N) (cutoffH N) tau
          (commonBetaLevel eps N) (rh N)) := by
    calc
      _ ≤ ((1 - r) * (g - d)) * H := mul_le_mul_of_nonneg_right hCoeff hH
      _ = ((1 - r) * H) * (g - d) := by ring
      _ ≤ (p * s) * (g - d) := mul_le_mul_of_nonneg_right hpS hdg
      _ = p * ((g - d) * s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDensity hp
  change (g - e) * H ≤ _
  nlinarith only [hD, hPP, hAct, mul_le_mul_of_nonneg_right hd8 hH,
    mul_le_mul_of_nonneg_right hrg hH, mul_nonneg he.le hH]

end

end ImbalancedChen
