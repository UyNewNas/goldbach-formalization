import ImbalancedChen.P4BLabelledPairDictionary
import ImbalancedChen.RealPhysicalUpperWeightBridge
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Mainline B: exact integer-shift outer sieve bridge

The frozen 2026-11-06 manuscript uses a *nonnegative smooth outer*
prime-pair weight, not a signed distribution estimate for the original
sharp indicator. That smooth outer weight can have genuine products
larger than N. Natural subtraction N - m then truncates to zero and
cannot represent a shifted progression when m > N.

All statements below use the genuine labelled pair source, one and the
same signed Q/rho, and the unconditional identity
m ≡ N [MOD q] iff q divides Nat.dist m N.
No new analytic hypotheses or numerical constants are inserted.

The pointwise upper sieve majorant is an explicit input already
supplied by the actual upper coefficient construction. The target V
may later be instantiated with the project's existing smooth physical
outer ramp after its own compilation and support checks.

SOURCE ONLY until the exact project branch has passed CI, kernel replay
and transitive axiom audit. This file proves no signed PP saving.
-/

namespace ImbalancedChen.P3BIntegerShift

noncomputable section
open scoped BigOperators
open Finset
open ImbalancedChen.Part3
open ImbalancedChen.P4BLabelledPairDictionary

/-- Valid for all moduli including zero, and all m,N including m>N. -/
theorem modEq_iff_dvd_dist (d m N : ℕ) :
    Nat.ModEq d m N ↔ d ∣ Nat.dist m N := by
  rcases le_total m N with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact Nat.modEq_iff_dvd' h
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact (Nat.ModEq.comm).trans (Nat.modEq_iff_dvd' h)

/-- Reindex any weighted divisor sum on an arbitrary finite product
carrier. Both signs of rho and the exact moving progression survive. -/
theorem sum_weighted_divisorSum_dist_eq_modEq
    {ι : Type*} (S : Finset ι) (product : ι → ℕ)
    (weight : ι → ℝ) (Q : Finset ℕ) (rho : ℕ → ℝ) (N : ℕ) :
    (∑ t ∈ S, weight t *
      physicalDivisorSum Q rho (Nat.dist (product t) N)) =
      ∑ q ∈ Q, rho q *
        ∑ t ∈ S, if Nat.ModEq q (product t) N then weight t else 0 := by
  classical
  unfold physicalDivisorSum
  calc
    (∑ t ∈ S, weight t *
        ∑ q ∈ Q, if q ∣ Nat.dist (product t) N then rho q else 0) =
      ∑ t ∈ S, ∑ q ∈ Q,
        rho q * (if Nat.ModEq q (product t) N then weight t else 0) := by
        apply sum_congr rfl
        intro t ht
        rw [mul_sum]
        apply sum_congr rfl
        intro q hq
        by_cases h : Nat.ModEq q (product t) N
        · have hdist : q ∣ Nat.dist (product t) N :=
            (modEq_iff_dvd_dist q (product t) N).mp h
          simp [h, hdist, mul_comm]
        · have hdist : ¬ q ∣ Nat.dist (product t) N :=
            fun hd => h ((modEq_iff_dvd_dist q (product t) N).mpr hd)
          simp [h, hdist]
    _ = _ := by
      rw [sum_comm]
      simp only [mul_sum]

/-- RealB is bounded by the weighted progression sum of any actual
nonnegative smooth outer majorant V of the original sharp W.

The pointwise sieve majorant makes each shifted divisor sum
nonnegative, including for outer products above N; hence V >= W
can be multiplied safely even though individual rho coefficients are
signed. No artificial sharp-distribution estimate is assumed.

The z and T+1 finite localization losses are retained explicitly. -/
theorem RealB_cast_le_labelled_outer_congruence_mass
    {b T : ℝ} (N z : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (V : (Fin 2 → Fin (N + 1)) → ℝ)
    (hb : b < 1) (hT : 0 ≤ T)
    (hWV : ∀ t ∈ labelledPrimeTuples 2 N, W b N T t ≤ V t)
    (hmajor : ∀ n : ℕ,
      (if Nat.Coprime n (sieveProduct N z) then (1 : ℝ) else 0) ≤
        physicalDivisorSum Q rho n) :
    (RealB b N : ℝ) ≤
      (∑ q ∈ Q, rho q *
        ∑ t ∈ labelledPrimeTuples 2 N,
          if Nat.ModEq q (labelledProduct t) N then V t else 0) +
        (z : ℝ) + (T + 1) := by
  let F : ℕ → ℝ := fun m => physicalDivisorSum Q rho (Nat.dist m N)
  have hSource :
      (∑ m ∈ realHalfProductSource b N T,
        physicalDivisorSum Q rho (N - m)) =
      ∑ m ∈ realHalfProductSource b N T, F m := by
    apply sum_congr rfl
    intro m hm
    have hmN : m ≤ N := (mem_realHalfProductSource.mp hm).1
    simp only [F, Nat.dist_eq_sub_of_le hmN]
  have hFnonneg (t : Fin 2 → Fin (N + 1))
      (_ht : t ∈ labelledPrimeTuples 2 N) :
      0 ≤ F (labelledProduct t) := by
    have h0 : 0 ≤ (if Nat.Coprime (Nat.dist (labelledProduct t) N)
          (sieveProduct N z) then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    exact h0.trans (hmajor (Nat.dist (labelledProduct t) N))
  have hCompare :
      (∑ t ∈ labelledPrimeTuples 2 N,
        W b N T t * F (labelledProduct t)) ≤
      ∑ t ∈ labelledPrimeTuples 2 N,
        V t * F (labelledProduct t) := by
    apply sum_le_sum
    intro t ht
    exact mul_le_mul_of_nonneg_right (hWV t ht) (hFnonneg t ht)
  have hOld := RealB_cast_le_sum_physicalDivisorSum_add_cap_cutoff
    N z Q rho hb hT hmajor
  calc
    (RealB b N : ℝ) ≤
        (∑ m ∈ realHalfProductSource b N T, F m) +
          (z : ℝ) + (T + 1) := by
      simpa only [hSource] using hOld
    _ = (∑ t ∈ labelledPrimeTuples 2 N,
          W b N T t * F (labelledProduct t)) + (z : ℝ) + (T + 1) := by
      rw [sum_labelled_W_eq_source b N T F]
    _ ≤ (∑ t ∈ labelledPrimeTuples 2 N,
          V t * F (labelledProduct t)) + (z : ℝ) + (T + 1) := by
      exact add_le_add (add_le_add hCompare le_rfl) le_rfl
    _ = (∑ q ∈ Q, rho q *
          ∑ t ∈ labelledPrimeTuples 2 N,
            if Nat.ModEq q (labelledProduct t) N then V t else 0) +
          (z : ℝ) + (T + 1) := by
      rw [sum_weighted_divisorSum_dist_eq_modEq
        (labelledPrimeTuples 2 N) labelledProduct V Q rho N]

/-- Exact physical density + coprime correction + signed PP of any outer labelled weight. -/
theorem labelled_outer_congruence_eq_density_coprime_signed_PP
    (N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (V : (Fin 2 → Fin (N + 1)) → ℝ) :
    (∑ q ∈ Q, rho q *
      ∑ t ∈ labelledPrimeTuples 2 N,
        if Nat.ModEq q (labelledProduct t) N then V t else 0) =
      (∑ t ∈ labelledPrimeTuples 2 N, V t) * physicalDensitySum Q rho +
      (∑ q ∈ Q, rho q *
        ((∑ t ∈ labelledPrimeTuples 2 N,
            if Nat.Coprime (labelledProduct t) q then V t else 0) -
          (∑ t ∈ labelledPrimeTuples 2 N, V t)) /
            (Nat.totient q : ℝ)) +
      primeProductSignedError 2 N N Q rho V := by
  classical
  have hErr (q : ℕ) :
      (∑ t ∈ labelledPrimeTuples 2 N,
        V t * ((if Nat.ModEq q (labelledProduct t) N then (1 : ℝ) else 0) -
          (if Nat.Coprime (labelledProduct t) q then (1 : ℝ) else 0) /
            (Nat.totient q : ℝ))) =
      (∑ t ∈ labelledPrimeTuples 2 N,
        if Nat.ModEq q (labelledProduct t) N then V t else 0) -
      (∑ t ∈ labelledPrimeTuples 2 N,
        if Nat.Coprime (labelledProduct t) q then V t else 0) /
          (Nat.totient q : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hprog :
        (∑ t ∈ labelledPrimeTuples 2 N,
          V t * (if Nat.ModEq q (labelledProduct t) N then (1 : ℝ) else 0)) =
        ∑ t ∈ labelledPrimeTuples 2 N,
          if Nat.ModEq q (labelledProduct t) N then V t else 0 := by
      apply sum_congr rfl
      intro t ht
      split_ifs <;> simp
    have hcop :
        (∑ t ∈ labelledPrimeTuples 2 N,
          V t * ((if Nat.Coprime (labelledProduct t) q then (1 : ℝ) else 0) /
            (Nat.totient q : ℝ))) =
        (∑ t ∈ labelledPrimeTuples 2 N,
          if Nat.Coprime (labelledProduct t) q then V t else 0) /
            (Nat.totient q : ℝ) := by
      calc
        _ = ∑ t ∈ labelledPrimeTuples 2 N,
              (V t * (if Nat.Coprime (labelledProduct t) q then (1 : ℝ) else 0)) /
                (Nat.totient q : ℝ) := by
                  apply sum_congr rfl
                  intro t ht
                  ring
        _ = (∑ t ∈ labelledPrimeTuples 2 N,
              V t * (if Nat.Coprime (labelledProduct t) q then (1 : ℝ) else 0)) /
                (Nat.totient q : ℝ) := by rw [← Finset.sum_div]
        _ = _ := by
          apply congrArg (fun x : ℝ => x / (Nat.totient q : ℝ))
          apply sum_congr rfl
          intro t ht
          split_ifs <;> simp
    rw [hprog, hcop]
  unfold physicalDensitySum primeProductSignedError
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [hErr q]
  ring

/-- The exact outer-weight finite upper inequality prescribed by the
manuscript: one physical density, one genuinely signed PP error, and
a visible coprime correction. Products above N were already handled
by Nat.dist; the two localization losses stay explicit. -/
theorem RealB_cast_le_labelled_outer_density_plus_PP
    {b T : ℝ} (N z : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (V : (Fin 2 → Fin (N + 1)) → ℝ)
    (hb : b < 1) (hT : 0 ≤ T)
    (hWV : ∀ t ∈ labelledPrimeTuples 2 N, W b N T t ≤ V t)
    (hmajor : ∀ n : ℕ,
      (if Nat.Coprime n (sieveProduct N z) then (1 : ℝ) else 0) ≤
        physicalDivisorSum Q rho n) :
    (RealB b N : ℝ) ≤
      (∑ t ∈ labelledPrimeTuples 2 N, V t) * physicalDensitySum Q rho +
      (∑ q ∈ Q, rho q *
        ((∑ t ∈ labelledPrimeTuples 2 N,
            if Nat.Coprime (labelledProduct t) q then V t else 0) -
          (∑ t ∈ labelledPrimeTuples 2 N, V t)) /
            (Nat.totient q : ℝ)) +
      primeProductSignedError 2 N N Q rho V + (z : ℝ) + (T + 1) := by
  have hbound := RealB_cast_le_labelled_outer_congruence_mass
    N z Q rho V hb hT hWV hmajor
  rw [labelled_outer_congruence_eq_density_coprime_signed_PP] at hbound
  exact hbound

end

end ImbalancedChen.P3BIntegerShift
