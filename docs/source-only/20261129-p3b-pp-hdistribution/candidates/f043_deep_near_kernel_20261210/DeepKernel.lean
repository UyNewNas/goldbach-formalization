import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
F043 near-restoration finite kernel, SOURCE_ONLY candidate.
Baseline ae3f483b3217dcd0c7cd30cbdaa210485b61ea62.
Exact target: NEAR_RESTORATION_MATH_20261210.md, first finite majorant.
P1 isolated /dev/shm job job_3c766d9fefb749638f3acf7a7b1789a9 submitted
with Lean 4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Status poll timed out, later session terminated; no PASS or axiom audit
result available. Do not import into accepted root yet.
The 37500 rational kernel and 250 pool regression checks from the previous
note were independently rerun locally this turn and passed.
Next: obtain compiler output, fix first causal diagnostic if any, bind
this exact kernel to lowBetaFarLargeDivisor before pool transfer.
-/

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Exact centered deep kernel from the near-restoration reduction. -/
def deepCenteredKernel (R S N q x : ℕ) : ℂ :=
  if N.Coprime q ∧ x.Coprime q then
    (∑ f ∈ q.divisors with R < f,
      ∑ e ∈ f.divisors with S < e,
        (ArithmeticFunction.moebius (f/e) : ℂ) *
          ((if Nat.ModEq e x N then (e.totient : ℂ) else 0) - 1)) /
        (q.totient : ℂ)
  else 0

theorem deepCenteredKernel_norm_le (R S N q x : ℕ) (hq : 0 < q) :
    ‖deepCenteredKernel R S N q x‖ ≤
      (q.divisors.card : ℝ) *
        ((∑ e ∈ q.divisors with Nat.ModEq e x N, (e.totient : ℝ)) +
          (q.divisors.card : ℝ)) / (q.totient : ℝ) := by
  let F (e : ℕ) : ℝ := (if Nat.ModEq e x N then (e.totient : ℝ) else 0) + 1
  have hF (e : ℕ) : 0 ≤ F e := by unfold F; split_ifs <;> positivity
  have hFsum : (∑ e ∈ q.divisors, F e) =
      (∑ e ∈ q.divisors with Nat.ModEq e x N, (e.totient : ℝ)) +
        (q.divisors.card : ℝ) := by
    simp only [F, sum_add_distrib, sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hterm (f e : ℕ) :
      ‖(ArithmeticFunction.moebius (f/e) : ℂ) *
        ((if Nat.ModEq e x N then (e.totient : ℂ) else 0) - 1)‖ ≤ F e := by
    rw [norm_mul]
    have hμ : ‖(ArithmeticFunction.moebius (f/e) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := f/e)
    refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
    refine (norm_sub_le _ _).trans_eq ?_
    unfold F
    split_ifs <;> simp
  unfold deepCenteredKernel
  split_ifs
  · rw [norm_div, Complex.norm_natCast, ← hFsum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ f ∈ q.divisors with R < f,
          ∑ e ∈ f.divisors with S < e, F e := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun e _ => hterm f e)
      _ ≤ ∑ f ∈ q.divisors with R < f, ∑ e ∈ q.divisors, F e := by
        apply sum_le_sum
        intro f hf
        exact sum_le_sum_of_subset_of_nonneg
          ((filter_subset _ _).trans
            (Nat.divisors_subset_of_dvd hq.ne' (Nat.dvd_of_mem_divisors (mem_filter.mp hf).1)))
          (fun e _ _ => hF e)
      _ ≤ ∑ _f ∈ q.divisors, ∑ e ∈ q.divisors, F e :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sum_nonneg fun e _ => hF e)
      _ = _ := by simp
  · rw [norm_zero, ← hFsum]
    positivity

#print axioms deepCenteredKernel_norm_le
end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
