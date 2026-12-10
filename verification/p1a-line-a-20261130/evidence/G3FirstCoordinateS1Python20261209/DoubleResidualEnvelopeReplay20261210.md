# G3 S1 double residual envelope isolated replay — 2026-12-10

Status: ISOLATED_ACTUAL_PROVIDER_REPLAY_PASS; not full module acceptance. Imported object provenance and independent kernel verification remain open.

Base 2ac1ab5ec95bbed17ec1c145eb794533cf94cd4e; pointwise source blob 9a3d8fa76d1762fb0d0013a84e56bcd7c43962bf, envelope source blob 65a7e9493d3c9a147ad6c7840f81224a5b065069, lower tail source blob 470c7dbc14a5cf3069ea503583634a202f3a1892. Verbatim original definition and theorem bodies; namespace wrappers and noncomputable sections preserved, unused open of absent moving-scale module omitted. Actual Euler normalization and positivity imported, no substitute hypotheses. Task f9bab8af5c3e4cea86b0771a65b4b03c failed at missing harmonic envelope object. Task 1bee6d24d53249039d8d55705679f693 passed the isolated envelope supplier but failed consumer due to absent actualSmallEulerProduct_pos import (sorryAx appeared only in failed diagnostic, not accepted). Corrected task 0f29be3b2ac842afa198792d189b2b2a exit 0, elapsed 4.525s, 2 CPU, 4096 MiB. Command lean --stdin; LEAN_PATH=/workspace/g19-runtime/lib plus existing package object roots (read-only). No G19 mutation or bulk rebuild.

```lean
import ImbalancedChen.ActualSmallEulerNormalization
import ImbalancedChen.RoughPowerParameters
namespace ImbalancedChen.P1OriginalSmallCutoffActualLowerTail
noncomputable section
def tailEnvelope (A B K R t : ℝ) : ℝ :=
  A * Real.exp (-t) + B * Real.exp (Real.sqrt K) * Real.exp (-t) *
    (Real.log (Nat.ceil R : ℝ)) ^ (-(1 / 3 : ℝ))


end
end ImbalancedChen.P1OriginalSmallCutoffActualLowerTail
namespace ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope
noncomputable section
theorem tailEnvelope_le_uniform_exp
    (A B K R t T : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : T ≤ t) (hlog : 1 ≤ Real.log (Nat.ceil R : ℝ)) :
    P1OriginalSmallCutoffActualLowerTail.tailEnvelope A B K R t ≤
      (A + B * Real.exp (Real.sqrt K)) * Real.exp (-T) := by
  have he : Real.exp (-t) ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)
  have hp : (Real.log (Nat.ceil R : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog (by norm_num)
  have hBexp : 0 ≤ B * Real.exp (Real.sqrt K) := by positivity
  unfold P1OriginalSmallCutoffActualLowerTail.tailEnvelope
  calc
    _ ≤ A * Real.exp (-t) + B * Real.exp (Real.sqrt K) * Real.exp (-t) := by
      apply add_le_add le_rfl
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp
        (mul_nonneg hBexp (Real.exp_pos _).le)
    _ ≤ A * Real.exp (-T) + B * Real.exp (Real.sqrt K) * Real.exp (-T) :=
      add_le_add (mul_le_mul_of_nonneg_left he hA)
        (mul_le_mul_of_nonneg_left he hBexp)
    _ = _ := by ring


end
end ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope
namespace ImbalancedChen.P1FifthMiddleNormalizedPointwise

noncomputable section
open Filter Topology
open P1OriginalFifthMovingHarmonicEnvelope
open P1OriginalSmallCutoffActualLowerTail

def logCoordinate (N : ℕ) (y : ℝ) : ℝ := Real.log y / Real.log (N : ℝ)

def tupleBudget (omega : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  omega / (2 * logCoordinate N y)

/-- Cubic exponential decay pays the Euler 1/x and leaves two powers of x. -/
theorem exp_inverse_div_le_quadratic (omega x : ℝ)
    (homega : 0 < omega) (hx : 0 < x) :
    Real.exp (-(omega / (2 * x))) / x ≤ 48 * x ^ 2 / omega ^ 3 := by
  let u : ℝ := omega / (2 * x)
  have hu : 0 < u := by dsimp [u]; positivity
  have hp := Real.pow_div_factorial_le_exp u hu.le 3
  norm_num at hp
  have hm := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-u)).le
  have hc : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hc] at hm
  have he : Real.exp (-u) ≤ 6 / u ^ 3 := by
    apply (le_div_iff₀ (pow_pos hu 3)).mpr
    nlinarith only [hm]
  calc
    _ ≤ (6 / u ^ 3) / x := div_le_div_of_nonneg_right he hx.le
    _ = _ := by
      dsimp [u]
      field_simp [homega.ne', hx.ne']
      <;> ring

/-- The genuine Euler normalization supplier gives exactly E/x. -/
theorem exists_actualEuler_normalized_logCoordinate_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ N cap : ℕ, 1 < N → Even N →
      ∀ y : ℝ, 4 ≤ y → y ≤ (cap : ℝ) →
      actualSmallEulerProduct N cap y * |Real.log (N : ℝ) / singularSeries N| ≤
        E / logCoordinate N y := by
  obtain ⟨E, hE, hEuler⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  refine ⟨E, hE, ?_⟩
  intro N cap hN hEven y hy hcap
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN := Real.log_pos hn
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hscale : 0 ≤ Real.log (N : ℝ) / singularSeries N :=
    div_nonneg hlogN.le (singularSeries_pos N).le
  rw [abs_of_nonneg hscale]
  calc
    _ ≤ (E * singularSeries N / Real.log y) *
        (Real.log (N : ℝ) / singularSeries N) :=
      mul_le_mul_of_nonneg_right (hEuler N cap (by omega) hEven y hy hcap) hscale
    _ = _ := by
      unfold logCoordinate
      field_simp [hlogN.ne', hlogy.ne', (singularSeries_pos N).ne']
      <;> ring

/-- Generic envelope bound: BOTH the A exp(-T) main deficit and the
B log(ceil R)^(-1/3) explicit error are included. -/
theorem exists_normalizedTailPair_quadratic_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ A B K omega : ℝ, 0 ≤ A → 0 ≤ B → 0 < omega →
      ∀ N cap : ℕ, 1 < N → Even N → ∀ y Rold Rnew : ℝ,
      4 ≤ y → y ≤ (cap : ℝ) →
      1 ≤ Real.log (Nat.ceil Rold : ℝ) → 1 ≤ Real.log (Nat.ceil Rnew : ℝ) →
      |Real.log (N : ℝ) / singularSeries N| *
        (actualSmallEulerProduct N cap y *
          (tailEnvelope A B K Rold (tupleBudget omega N y) +
            tailEnvelope A B K Rnew (tupleBudget omega N y))) ≤
        (96 * E * (A + B * Real.exp (Real.sqrt K)) / omega ^ 3) *
          (logCoordinate N y) ^ 2 := by
  obtain ⟨E, hE, hEuler⟩ := exists_actualEuler_normalized_logCoordinate_bound
  refine ⟨E, hE, ?_⟩
  intro A B K omega hA hB homega N cap hN hEven y Rold Rnew hy hcap hlo hln
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 < logCoordinate N y :=
    div_pos (Real.log_pos (by linarith : 1 < y)) (Real.log_pos hn)
  have hold := tailEnvelope_le_uniform_exp A B K Rold
    (tupleBudget omega N y) (tupleBudget omega N y) hA hB le_rfl hlo
  have hnew := tailEnvelope_le_uniform_exp A B K Rnew
    (tupleBudget omega N y) (tupleBudget omega N y) hA hB le_rfl hln
  have hV := (actualSmallEulerProduct_pos N cap y hEven).le
  have he := hEuler N cap hN hEven y hy hcap
  have hP : 0 ≤ A + B * Real.exp (Real.sqrt K) := by positivity
  calc
    _ ≤ |Real.log (N : ℝ) / singularSeries N| *
        (actualSmallEulerProduct N cap y *
          (2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-tupleBudget omega N y))) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hV
      linarith [hold, hnew]
    _ = (actualSmallEulerProduct N cap y * |Real.log (N : ℝ) / singularSeries N|) *
        (2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-tupleBudget omega N y)) := by ring
    _ ≤ (E / logCoordinate N y) *
        (2 * (A + B * Real.exp (Real.sqrt K)) * Real.exp (-tupleBudget omega N y)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = (2 * E * (A + B * Real.exp (Real.sqrt K))) *
        (Real.exp (-(omega / (2 * logCoordinate N y))) / logCoordinate N y) := by
      unfold tupleBudget
      ring
    _ ≤ (2 * E * (A + B * Real.exp (Real.sqrt K))) *
        (48 * (logCoordinate N y) ^ 2 / omega ^ 3) :=
      mul_le_mul_of_nonneg_left (exp_inverse_div_le_quadratic omega _ homega hx) (by positivity)
    _ = _ := by ring


end
end ImbalancedChen.P1FifthMiddleNormalizedPointwise
#print axioms ImbalancedChen.actualSmallEulerProduct_pos
#print axioms ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.tailEnvelope_le_uniform_exp
#print axioms ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_normalizedTailPair_quadratic_bound
```

Actual output:
```text
Lean (version 4.33.0-rc1, x86_64-unknown-linux-gnu, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
5c59c3c4df5c90f0f502e5a2801abb22b92878fc2e465fabd1c36f55647e130c  /workspace/g19-runtime/lib/ImbalancedChen/ActualSmallEulerNormalization.olean
6cafd6acb50172071484dc349f8d37abff4d0a86d89a356ab6ec2c3ccae50bc1  /workspace/g19-runtime/lib/ImbalancedChen/RoughPowerParameters.olean
e22ed375f43b9fd8c53cec44ce63982c97d8adf768e553e296bdf1a6749991fb  /workspace/g19-runtime/lib/MathlibNt/SieveTheory/Arithmetic/MertensTheorem.olean
<stdin>:70:6: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
<stdin>:94:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
<stdin>:94:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'ImbalancedChen.actualSmallEulerProduct_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.P1OriginalFifthMovingHarmonicEnvelope.tailEnvelope_le_uniform_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_normalizedTailPair_quadratic_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Both existing envelope supplier and exact double residual consumer now independently re-elaborated with foundational axioms only. The first two pointwise nodes were re-used verbatim, not counted twice. No new F closure or numerical coverage. Next indispensable node exists_actualMinus_normalized_quadratic_bound, whose actual supplier exists_actualMinus_pair_exp_bound must be re-used/checked, not assumed. Full G3 remains open.
