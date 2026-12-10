# G3 S1 actual Euler consumer isolated replay — 2026-12-10

Status: ISOLATED_ACTUAL_PROVIDER_REPLAY_PASS. Not full module acceptance; imported object provenance and independent kernel verification remain open.
Base 4b40ef113048e672bb4ad81f80f41f070897d9be; source blob 9a3d8fa76d1762fb0d0013a84e56bcd7c43962bf. Verbatim logCoordinate and Euler theorem bodies; original noncomputable section restored in replay wrapper. No mathematical source modification.
First retry 29ec678acf7643e38426add18f0b77f7 resolved MathlibNt imports using existing /workspace/g19-runtime/lib read-only; exit 1 due to omitted noncomputable section in extraction wrapper. Corrected replay 17985fd8b1e8437c8cb0c0cd7561c37e exit 0, elapsed 7.721s, 2 CPU, 4096 MiB. Command lean --stdin; LEAN_PATH=/workspace/g19-runtime/lib plus existing .lake package object roots. No G19 mutation, no bulk rebuild.

```lean
import ImbalancedChen.ActualSmallEulerNormalization
namespace ImbalancedChen.P1FifthMiddleNormalizedPointwise
noncomputable section
def logCoordinate (N : ℕ) (y : ℝ) : ℝ := Real.log y / Real.log (N : ℝ)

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


end
end ImbalancedChen.P1FifthMiddleNormalizedPointwise
#print axioms ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualEuler_normalized_logCoordinate_bound
#print axioms ImbalancedChen.exists_actualSmallEulerProduct_le_singularSeries_log
```

Actual output:
```text
Lean (version 4.33.0-rc1, x86_64-unknown-linux-gnu, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
5c59c3c4df5c90f0f502e5a2801abb22b92878fc2e465fabd1c36f55647e130c  /workspace/g19-runtime/lib/ImbalancedChen/ActualSmallEulerNormalization.olean
e22ed375f43b9fd8c53cec44ce63982c97d8adf768e553e296bdf1a6749991fb  /workspace/g19-runtime/lib/MathlibNt/SieveTheory/Arithmetic/MertensTheorem.olean
<stdin>:27:10: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
<stdin>:27:10: warning: 'ring' tactic does nothing

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'ImbalancedChen.P1FifthMiddleNormalizedPointwise.exists_actualEuler_normalized_logCoordinate_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.exists_actualSmallEulerProduct_le_singularSeries_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Actual consumer of this theorem is exists_normalizedTailPair_quadratic_bound. Both the exact Euler consumer and actual imported Euler normalization supplier print only the standard foundational axioms. No new proof hypothesis, no substitute mathematical objects. Imported object hashes observed, not yet matched to complete pinned source/build receipts. No newly closed S1 or original F formula; no numerical coverage. Next necessary action: exact double residual consumer with original tailEnvelope definition and actual tailEnvelope_le_uniform_exp supplier, reusing existing historical replay or compatible object and audit its origin; no new lemma. G3 root remains open.
