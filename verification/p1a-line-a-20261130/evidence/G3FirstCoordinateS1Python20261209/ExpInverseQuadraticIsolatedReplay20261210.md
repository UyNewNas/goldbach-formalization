# G3 S1: isolated original exponential bound replay (2026-12-10)

Status: ISOLATED_LEAN_REPLAY_PASS; full project module and actual consumer NOT_ACCEPTED.
Working source commit: c22c1902de29c7d904e812044fa1f95ff59a6f80; source blob 9a3d8fa76d1762fb0d0013a84e56bcd7c43962bf, lines 29–50. Original declaration body retained verbatim; only isolated Mathlib imports and namespace wrappers used. Local project source differs (see actual output); no claim that local source or project olean matches. Manifest blob matches, Lean binary version reported; complete package object provenance and independent kernel replay remain unaudited.

Task 1110f1cc13fa49678d4bd5c143b0d030; exit 0; elapsed 8.742 s; 2 CPUs, 4096 MiB request. Exact check: `lean --stdin` with existing package LEAN_PATH, no full Lake build. The first attempted command stopped at broken git worktree metadata (exit 128 before Lean), replaced by direct Lean invocation.

## Replayed source
```lean
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
namespace ImbalancedChen.P1FifthMiddleNormalizedPointwise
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


end ImbalancedChen.P1FifthMiddleNormalizedPointwise
#print axioms ImbalancedChen.P1FifthMiddleNormalizedPointwise.exp_inverse_div_le_quadratic
```

## Actual compiler output
```text
Lean (version 4.33.0-rc1, x86_64-unknown-linux-gnu, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
lake-manifest.json 86cb11a7a4b1c8ee3cd1d583985b4c7877933a4f
ImbalancedChen/P1FifthMiddleNormalizedPointwise.lean c391030f21d448637e4d2d5397f55bfa9c89cc51
expected manifest 86cb11a7a4b1c8ee3cd1d583985b4c7877933a4f; source 9a3d8fa76d1762fb0d0013a84e56bcd7c43962bf
LEAN_PATH=.lake/packages/Qq/.lake/build/lib/lean:.lake/packages/batteries/.lake/build/lib/lean:.lake/packages/LeanSearchClient/.lake/build/lib/lean:.lake/packages/plausible/.lake/build/lib/lean:.lake/packages/proofwidgets/.lake/build/lib/lean:.lake/packages/mathlib/.lake/build/lib/lean:.lake/packages/importGraph/.lake/build/lib/lean:.lake/packages/aesop/.lake/build/lib/lean
<stdin>:24:6: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exp_inverse_div_le_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Terminal delta
S1/G3: the original scalar exponential-to-quadratic bound now has an isolated successful Lean check and printed standard axioms (propext, Classical.choice, Quot.sound). Actual consumer is exists_normalizedTailPair_quadratic_bound in the same module. Missing actual Euler normalization and tailEnvelope supplier object provenance, full module compilation and consumer instantiation remain open. No new numerical coverage, no newly closed F formula, no G3 closure. No new proof statement or helper introduced. The other actual suppliers are not treated as proved from the isolated replay. Next indispensable action: recover compatible actual provider objects or confirm existing receipts before actual consumer check. No bulk rebuild, no G19 change.
