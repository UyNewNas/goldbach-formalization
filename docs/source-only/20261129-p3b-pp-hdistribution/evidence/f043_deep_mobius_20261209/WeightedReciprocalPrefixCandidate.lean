import SharpReciprocalPrefixNarrowCandidate
import ReciprocalPhaseVariation
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Intervals

/-! Isolated actual signed weighted reciprocal prefix, F043.
The Abel proof block is copied from P3BSharpTwoLongMellin.lean
blob a5a9e1ad4c6f9b9fea3f19b5c7a3fa865090c5b6 lines 18–64.
Reuse the accepted sharp prefix and literal phase variation; no new analytic input. -/
namespace ImbalancedChen.P3BSharpTwoLongMellin
noncomputable section
open Finset
open scoped BigOperators
def intervalVariation (L H : ℕ) (f : ℕ → ℂ) : ℝ :=
  ‖f H‖ + ∑ n ∈ Ioc L (H - 1), ‖f (n + 1) - f n‖

theorem intervalVariation_nonneg (L H : ℕ) (f : ℕ → ℂ) :
    0 ≤ intervalVariation L H f :=
  add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

/-- Discrete Abel with literal Ioc prefixes; the lower endpoint
has zero prefix, including an empty interval. -/
private theorem weighted_Ioc_prefix_bound
    (L H : ℕ) (f k : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ U ≤ H, ‖∑ n ∈ Ioc L U, k n‖ ≤ B) :
    ‖∑ n ∈ Ioc L H, f n * k n‖ ≤ intervalVariation L H f * B := by
  classical
  by_cases hLH : L < H
  · let g (n : ℕ) := if L < n then k n else 0
    have heq (U : ℕ) :
        (∑ n ∈ range (U + 1), g n) = ∑ n ∈ Ioc L U, k n := by
      simp only [g, ← sum_filter]
      congr 1
      ext n
      simp only [mem_Ioc, mem_filter, mem_range]
      omega
    have hweighted : (∑ n ∈ Ioc L H, f n * k n) =
        ∑ n ∈ Ioc L H, f n * g n := by
      apply sum_congr rfl
      intro n hn
      simp only [g, if_pos (mem_Ioc.mp hn).1]
    have hAbel := sum_Ioc_by_parts f g hLH
    simp only [smul_eq_mul, heq, Ioc_self, sum_empty, mul_zero, sub_zero] at hAbel
    rw [hweighted, hAbel]
    calc
      _ ≤ ‖f H * (∑ n ∈ Ioc L H, k n)‖ +
          ‖∑ n ∈ Ioc L (H - 1), (f (n+1) - f n) * (∑ u ∈ Ioc L n, k u)‖ :=
        norm_sub_le _ _
      _ ≤ ‖f H‖ * B + ∑ n ∈ Ioc L (H - 1), ‖f (n+1) - f n‖ * B := by
        apply add_le_add
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hp H le_rfl) (norm_nonneg _)
        · refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hp n ((mem_Ioc.mp hn).2.trans (Nat.sub_le _ _))) (norm_nonneg _)
      _ = _ := by rw [intervalVariation, add_mul, sum_mul]
  · rw [Ioc_eq_empty_of_le (Nat.le_of_not_gt hLH)]
    simp only [sum_empty, norm_zero]
    exact mul_nonneg (intervalVariation_nonneg L H f) hB

open ImbalancedChen.Part3
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The actual sign pair in reciprocal_actual_pair_phase:
the modular inverse has frequency -C and the reciprocal real phase has C.
The zero mode retains its exact gcd. -/
theorem norm_weighted_reciprocal_Ioc_le
    (L l u : ℕ) [NeZero L] (hL : 2 ≤ L) (C : ℤ) (hlu : l < u) :
    ‖∑ q ∈ Ioc l u,
      Complex.exp (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ))) *
        reciprocalPhase L (-C) (q : ZMod L)‖ ≤
      (1 + (2*Real.pi * |(C : ℝ)| / (L : ℝ))/(l+1 : ℕ)) *
        (2 * (L.divisors.card : ℝ)^2 * Real.sqrt L * (1 + Real.log L) +
          (((u-l : ℕ) : ℝ)/L) * (L.gcd C.natAbs : ℝ)) := by
  let f (q : ℕ) := Complex.exp
    (2 * Real.pi * Complex.I * (C : ℂ) / ((L : ℂ)*(q : ℂ)))
  let k (q : ℕ) := reciprocalPhase L (-C) (q : ZMod L)
  let B : ℝ := 2 * (L.divisors.card : ℝ)^2 * Real.sqrt L * (1 + Real.log L) +
          (((u-l : ℕ) : ℝ)/L) * (L.gcd C.natAbs : ℝ)
  have hlog : 0 ≤ Real.log (L : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp (v : ℕ) (hv : v ≤ u) : ‖∑ q ∈ Ioc l v, k q‖ ≤ B := by
    have h := norm_reciprocal_Ioc_le L hL (-C) l v
    simp only [Int.natAbs_neg] at h
    refine h.trans ?_
    dsimp [B]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le_sub_right hv l) (Nat.cast_nonneg _)
  have hvar : intervalVariation l u f ≤
      1 + (2*Real.pi * |(C : ℝ)| / (L : ℝ))/(l+1 : ℕ) := by
    exact reciprocal_phase_Ioc_variation_le L l u C (by omega) hlu
  exact (weighted_Ioc_prefix_bound l u f k B hB hp).trans
    (mul_le_mul_of_nonneg_right hvar hB)
end
end ImbalancedChen.P3BSharpTwoLongMellin
#print axioms ImbalancedChen.P3BSharpTwoLongMellin.norm_weighted_reciprocal_Ioc_le
