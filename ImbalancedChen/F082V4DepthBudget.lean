import Mathlib.Tactic

/-! Scalar budget from V4 Feedback.md. Actual admissible path and continuous
row mass licences must be supplied separately; the integer check does not
supply an upper bound for continuous coefficients. -/
namespace ImbalancedChen.F082V4DepthBudget

def amp : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + 12 * amp n

theorem amp_nonneg (n : ℕ) : 0 ≤ amp n := by
  induction n with
  | zero => norm_num [amp]
  | succ n ih => simp only [amp]; linarith

theorem amp_closed (n : ℕ) : 11 * amp n = 12^(n+1)-1 := by
  induction n with
  | zero => norm_num [amp]
  | succ n ih =>
    rw [amp, pow_succ]
    linarith

theorem budget_step {d : ℕ} {delta mass child err : ℝ}
    (hd : 0 ≤ delta) (hm : 0 ≤ mass) (hm12 : mass ≤ 12)
    (hc : child ≤ delta * amp d)
    (he : err ≤ delta + mass * child) : err ≤ delta * amp (d+1) := by
  calc
    err ≤ delta + mass * child := he
    _ ≤ delta + mass * (delta * amp d) := by gcongr
    _ ≤ delta + 12 * (delta * amp d) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right hm12
        (mul_nonneg hd (amp_nonneg d))) _
    _ = delta * amp (d+1) := by rw [amp]; ring

theorem path_length (rounds seedEdges baseEdges terminalEdges : ℕ)
    (hr : rounds ≤ 430) (hs : seedEdges ≤ 8)
    (hb : baseEdges ≤ 1) (ht : terminalEdges ≤ 1) :
    rounds + seedEdges + baseEdges + terminalEdges ≤ 440 := by omega

theorem residual_lower {L0 : ℝ} (L : ℕ → ℝ) (h0 : L0 ≤ L 0)
    (hstep : ∀ n, L n / 101 ≤ L (n+1)) (d : ℕ) :
    L0 / 101^d ≤ L d := by
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    calc
      L0 / 101^(d+1) = (L0 / 101^d) / 101 := by rw [pow_succ, div_div]
      _ ≤ L d / 101 := div_le_div_of_nonneg_right ih (by norm_num)
      _ ≤ L (d+1) := hstep d

#print axioms amp_closed
#print axioms budget_step
#print axioms path_length
#print axioms residual_lower
end ImbalancedChen.F082V4DepthBudget
