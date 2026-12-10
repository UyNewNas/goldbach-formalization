import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.NatDivisors

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Apache-2.0 backport of the explicit multiplicative divisor bound from
Google DeepMind Formal Papers / PaperLib,
commit 4573418837ba257bb7b870b5536c64527b803642,
PaperLib/NumberTheory/Divisor/WigertBound.lean (upstream blob 52fe235fbc987f38c446c04c528790e21b35465e).

The upstream tree pins Lean 4.36.0 / Mathlib v4.36. This project is pinned
to Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Only the exact multiplicative bound and its proof dependencies are backported;
the later Wigert-threshold results are not imported. No upstream build status
is assumed in this environment; this file must pass the local pinned build.
-/


/-!
# Explicit Multiplicative and Wigert Upper Bounds on the Divisor Function

This module establishes explicit, fully effective upper bounds on the natural-number divisor-count
function `n.divisors.card` (`τ(n)`):

1. For every `ε > 0` and every `n : ℕ`, `(n.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * n ^ ε`
   with explicit constant `divisorRpowBoundConst ε = ((2 ^ ε) / (2 ^ ε - 1)) ^ (⌊2 ^ (1 / ε)⌋₊ + 1)`
   via prime-power multiplicativity and Bernoulli's inequality.
2. Optimizing `ε = (3 / 4) / log (log x)` yields an effective Wigert-type sub-polynomial bound
   `(x.divisors.card : ℝ) ≤ exp ((4 / 5) * log x / log (log x))` for all `x ≥ wigertThreshold`
   (`⌈exp (exp 400)⌉₊`), together with the global all-`x ≥ 3` bound with constant `400`, proved
   under standard Lean axioms.

## Main definitions

* `PaperLib.Nat.divisorRpowBoundConst`: explicit multiplicative constant
  `((2 ^ ε) / (2 ^ ε - 1)) ^ (⌊2 ^ (1 / ε)⌋₊ + 1)` for the `O_ε(n ^ ε)` divisor bound.
* `PaperLib.Nat.wigertThreshold`, `PaperLib.Nat.wigertGlobalConst`: explicit threshold
  `⌈exp (exp 400)⌉₊` and global constant `400` for effective Wigert divisor bounds.

## Main results

* `PaperLib.Nat.divisorRpowBoundConst_pos`: strict positivity of `divisorRpowBoundConst ε` for
  `0 < ε`.
* `PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`: for all `0 < ε` and `x : ℕ`,
  `(x.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (x : ℝ) ^ ε`.
* `PaperLib.Nat.card_divisors_le_exp_four_fifths_log_div_log_log`: effective Wigert bound
  `(x.divisors.card : ℝ) ≤ exp ((4 / 5) * log x / log (log x))` for `x ≥ wigertThreshold`.
* `PaperLib.Nat.card_divisors_le_exp_global`: global Wigert-type bound
  `(x.divisors.card : ℝ) ≤ exp (400 * log x / log (log x))` for all `x ≥ 3`.

## References

* Severin Wigert, *Sur l'ordre de grandeur du nombre des diviseurs d'un entier*, Arkiv för
  Matematik, Astronomi och Fysik 3 (1907), no. 18, 1–9.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th edition, Oxford
  University Press, 2008, ISBN 978-0-19-921986-5, Section 18.1, Theorem 315.
-/


open scoped BigOperators

namespace PaperLib.Nat

/-! ### Explicit `O_ε(x ^ ε)` Multiplicative Divisor Bound -/

/-- Explicit multiplicative constant `((2 ^ ε) / (2 ^ ε - 1)) ^ (⌊2 ^ (1 / ε)⌋₊ + 1)` bounding
`x.divisors.card / x ^ ε` across all `x : ℕ` for any `ε > 0`. -/
noncomputable def divisorRpowBoundConst (ε : ℝ) : ℝ :=
  ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1)

/-- Power-expression characterization of `divisorRpowBoundConst`. -/
theorem divisorRpowBoundConst_eq_pow (ε : ℝ) :
    divisorRpowBoundConst ε =
      ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) := by rfl

/-- For every `0 < ε`, `1 ≤ divisorRpowBoundConst ε`. -/
theorem one_le_divisorRpowBoundConst {ε : ℝ} (hε : 0 < ε) : 1 ≤ divisorRpowBoundConst ε := by
  have h2ε : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hbase : 1 ≤ (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  exact one_le_pow₀ hbase

/-- For every `0 < ε`, `0 < divisorRpowBoundConst ε`. -/
theorem divisorRpowBoundConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < divisorRpowBoundConst ε :=
  lt_of_lt_of_le zero_lt_one (one_le_divisorRpowBoundConst hε)

private lemma prime_factor_divisor_term_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ≤
      (if p ≤ ⌊(2 : ℝ) ^ (1 / ε)⌋₊ then (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) else 1) *
        (((p ^ k : ℕ) : ℝ) ^ ε) := by
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := _root_.Nat.cast_nonneg p
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpk_rpow : (((p ^ k : ℕ) : ℝ) ^ ε) = ((p : ℝ) ^ ε) ^ k := by
    rw [_root_.Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_nn,
      mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
  rw [hpk_rpow]
  split_ifs with hle
  · have h2ε_gt1 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
    have hsub_pos : 0 < (2 : ℝ) ^ ε - 1 := by linarith
    have hbern := one_add_mul_le_pow (a := (2 : ℝ) ^ ε - 1) (by linarith) (k + 1)
    rw [show 1 + ((2 : ℝ) ^ ε - 1) = (2 : ℝ) ^ ε by ring, pow_succ'] at hbern
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) * ((2 : ℝ) ^ ε) ^ k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsub_pos]
      linarith
    have hpow_le : ((2 : ℝ) ^ ε) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
      pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) k
    exact hk_le.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  · rw [one_mul]
    have hp_gt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) :=
      (_root_.Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (by omega : _ + 1 ≤ p))
    have hpε_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_gt.le hε.le
    have hk2 : k + 1 ≤ 2 ^ k := _root_.Nat.succ_le_of_lt _root_.Nat.lt_two_pow_self
    calc ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk2
      _ = (2 : ℝ) ^ k := by push_cast; rfl
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) hpε_ge2 k

/-- Explicit multiplicative divisor bound: for every `ε > 0` and every `x : ℕ`,
`(x.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (x : ℝ) ^ ε`. -/
theorem card_divisors_le_divisorRpowBoundConst_mul_rpow {ε : ℝ} (hε : 0 < ε) (x : ℕ) :
    (x.divisors.card : ℝ) ≤ divisorRpowBoundConst ε * (x : ℝ) ^ ε := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [Real.zero_rpow hε.ne']
  · rw [_root_.Nat.card_divisors hx0]
    change (((∏ p ∈ x.primeFactors, (x.factorization p + 1) : ℕ) : ℝ)) ≤ _
    let M : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊
    let c : ℕ → ℝ := fun p ↦ if p ≤ M then (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) else 1
    have hprod_le :
        (∏ p ∈ x.primeFactors, ((x.factorization p + 1 : ℕ) : ℝ)) ≤
          (∏ p ∈ x.primeFactors, c p) *
            ∏ p ∈ x.primeFactors, (((p ^ x.factorization p : ℕ) : ℝ) ^ ε) := by
      rw [← Finset.prod_mul_distrib]
      gcongr with p hp
      exact prime_factor_divisor_term_le hε (_root_.Nat.prime_of_mem_primeFactors hp)
        (x.factorization p)
    have hx_rpow :
        (∏ p ∈ x.primeFactors, (((p ^ x.factorization p : ℕ) : ℝ) ^ ε)) = (x : ℝ) ^ ε := by
      have hprod_pow : ∀ s : Finset ℕ,
          (∏ p ∈ s, (((p ^ x.factorization p : ℕ) : ℝ) ^ ε)) =
            (∏ p ∈ s, ((p ^ x.factorization p : ℕ) : ℝ)) ^ ε := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [Real.one_rpow]
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons, ih,
            Real.mul_rpow (_root_.Nat.cast_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ _root_.Nat.cast_nonneg _)]
      rw [hprod_pow, ← _root_.Nat.cast_prod]
      congr 2
      rw [← _root_.Nat.support_factorization x]
      exact _root_.Nat.prod_factorization_pow_eq_self hx0
    have hc_le : (∏ p ∈ x.primeFactors, c p) ≤ divisorRpowBoundConst ε := by
      have h2ε_gt1 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
      have hbase : 1 ≤ (2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1) :=
        (one_le_div (by linarith)).mpr (by linarith)
      have hite : (∏ p ∈ x.primeFactors, c p) =
          ((2 : ℝ) ^ ε / ((2 : ℝ) ^ ε - 1)) ^ (x.primeFactors.filter (· ≤ M)).card := by
        dsimp [c]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hcard_le : (x.primeFactors.filter (· ≤ M)).card ≤ M + 1 := by
        have hsub : x.primeFactors.filter (· ≤ M) ⊆ Finset.range (M + 1) := fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.mpr (_root_.Nat.lt_succ_of_le hp.2)
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (M + 1))
      rw [hite, divisorRpowBoundConst]
      exact pow_le_pow_right₀ hbase hcard_le
    calc ((∏ p ∈ x.primeFactors, (x.factorization p + 1) : ℕ) : ℝ)
        = ∏ p ∈ x.primeFactors, ((x.factorization p + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (∏ p ∈ x.primeFactors, c p) * (x : ℝ) ^ ε := by rwa [hx_rpow] at hprod_le
      _ ≤ divisorRpowBoundConst ε * (x : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (_root_.Nat.cast_nonneg x) ε)


end PaperLib.Nat

#print axioms PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
