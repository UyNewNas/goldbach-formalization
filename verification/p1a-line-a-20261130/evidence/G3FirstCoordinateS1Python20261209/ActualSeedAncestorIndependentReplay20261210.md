# G3 S1 old4 dictionary — independent seed ancestor split, 2026-12-10

Base 00d19a1d94a41d2d4ea4184c3d80bbbc2457bd6e. OPEN / NOT_ACCEPTED. Combined Old4Exponent task 20818d1bd2884673a2306cbb694919a7 terminated exit 124, no axiom reports, wall 145.99s, user 5.85s, sys 133.14s, RSS 4096048 KiB, major faults 8549. No mathematical error established. Preserve already accepted OwnerEligibility. No repeat of combined import. 
```text
AVAILABLE_KIB=19065660
REPLAY=/workspace/g3-s1-old4-exponent-dictionary-20261210.9KtUCH/Old4Exponent.lean
2f378b146a9177cb716946b89a8531057680f67c03b213cb770b1fb849da1549  /workspace/g3-s1-old4-exponent-dictionary-20261210.9KtUCH/Old4Exponent.lean
Command exited with non-zero status 124
WALL=145.99 USER=5.85 SYS=133.14 RSS=4096048 MAJFAULT=8549

```

Independent exact original seedExponent definition and seedExponent_ancestor_four theorem from blob fde349120fa6a7a8e7a4ca6150bdbd5fdc85beaa. Their proof only needs original raw-Q3 provider and historical ancestor nesting; omit the entire handoff prefix (including ActualDomination). Candidate reduced import, not yet confirmed. Task 21efc689199149ee8c1a6989498c0339, initial queued; 2 CPU, 10000 MiB, 13 GiB available gate, -j1, 145s inner deadline, 165s outer. Original shared roots read-only. No new hypotheses or proof changes. Require terminal exit 0, axiom report standard only, object hash and SEED_ANCESTOR_PASS. Then reuse this module with ActualDomination for original exponent4 and old4_exponent_on_fifth_cell. If independent split times out, stop repeated attempts on this worker pending actual runtime recovery. No F/S1 closure; full module and independent kernel review remain open.

```lean
import ImbalancedChen.P1CoarseFirstCubeFallbackMargin
import ImbalancedChen.FirstExitHistoricalLevels
namespace ImbalancedChen.P1OriginalVariableFourthContinuation
noncomputable section
open scoped Classical BigOperators
open HistoricalThirdCoarse VariableEnvelope
def seedExponent (e chi : ℝ) (m : ℕ) (omega N : ℝ) (history : List ℕ) : ℝ :=
  P1CoarseFirstCubeFallbackMargin.effectiveExponent e chi m omega N (rosserAncestor 3 history)

theorem seedExponent_ancestor_four (e chi : ℝ) (m : ℕ) (omega N : ℝ)
    (history : List ℕ) :
    seedExponent e chi m omega N (rosserAncestor 4 history) =
      seedExponent e chi m omega N history := by
  unfold seedExponent
  rw [rosserAncestor_nested 3 4 (by omega)]
#print axioms seedExponent_ancestor_four
end
end ImbalancedChen.P1OriginalVariableFourthContinuation
```
