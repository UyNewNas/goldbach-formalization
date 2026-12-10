# G3 S1 actual full-cell integrability replay PASS — 2026-12-10

Status: ISOLATED_ACTUAL_PROVIDER_REPLAY_PASS. Full original coarse kernel integrability proved in replay with actual Cauchy provider, not conditional surrogate. No original module/root/F/S1 acceptance. Complete imported-object provenance and independent leanchecker verification remain open.

Base ace8d14d50b609aa2cc9840c907f47ad44098235. Exact prior source hashes and extraction procedure in ReusableCauchyPrefix20261210.md and FullCellIntegrabilityBlockedReplay20261210.md. Task 8db6879a4b5a49c78da920a73211b8c2 exit 0, elapsed 395.066s (combined prefix compile, import test and tail). 2 CPU, 6144 MiB request, timeout 420s. Cache root /workspace/g3-s1-reusable-prefix-20261210.QkniD0. ZeroCutoff.olean SHA256 b50d2ff6a199bf197062e3979829c69fb5ae8d0f32e5342215ccf09aa6852f47. Independently imported in lean --stdin and actual zero-cutoff limit axiom closure clean. FullIntegralTail.lean SHA256 d0926365db576e88d43a46d3c9d5fc4944d4ffbb5a359b36680891de2792d619, 17922 bytes. Repaired source exact suffix with only original declarations and original target theorem bodies, no new mathematical assumption. All seven full integral tail axiom reports only propext, Classical.choice, Quot.sound. Warnings only. No G19/C mutations.

## Actual output
```text
CACHE_ROOT=/workspace/g3-s1-reusable-prefix-20261210.QkniD0
Lean (version 4.33.0-rc1, x86_64-unknown-linux-gnu, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
35a9ca6f6feae3af4b1a74b6ad185e6b723702d47cc1ed41f7952bf67f28a849  lake-manifest.json
d31d653be3d38e8a23fe3b2fbbbd17669cec93aa924f77e37c1b3d3521147f8d  /workspace/g3-s1-reusable-prefix-20261210.QkniD0/ZeroCutoff.lean
TAIL_BYTES 17922
d0926365db576e88d43a46d3c9d5fc4944d4ffbb5a359b36680891de2792d619  /workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean

PHASE_PREFIX_START
b50d2ff6a199bf197062e3979829c69fb5ae8d0f32e5342215ccf09aa6852f47  /workspace/g3-s1-reusable-prefix-20261210.QkniD0/ZeroCutoff.olean
ba46c8f7e7909c5f7290e1a681bd53bdfebf7891d5563b1c8cbd3892639fef81  /workspace/g3-s1-reusable-prefix-20261210.QkniD0/prefix.log
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_cutoff_difference_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.cauchy_selectedIntegral_at_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_selectedIntegral_zero_cutoff_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

PHASE_PREFIX_PASS
'ImbalancedChen.P1OriginalFifthZeroCutoffLimit.exists_selectedIntegral_zero_cutoff_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

PHASE_TAIL_START
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:16:65: warning: This simp argument is unused:
  and_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [jointRegion, currentExponent, inactiveRegion, hr, hlt]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:34:33: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:48:34: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:49:31: warning: `Set.setOf_false` has been deprecated: Use `Set.ofPred_false` instead
/workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean:177:29: warning: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.truncatedCell_aecover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.kernel_nonneg_on_fullCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.cellIntegral_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.integrableOn_kernel_fullCell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.tendsto_cellIntegral_fullCellIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.tendsto_selectedIntegral_fullSelectedIntegral_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1OriginalFifthUntruncatedIntegral.tendsto_selectedIntegral_fullSelectedIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

PHASE_TAIL_PASS

```

## Next
Only actual coarse majorant consumer needed, not same-coarse arithmetic mean. Task 9dbd0002bc134331aa4a85a056471b97 submitted to generate separate tail object from verified prefix and replay minimal original coarseMajorant consumer. Check terminal receipt before counting. Prefix object exists in compiler workspace; actual binary GitHub Release upload unsupported by current GitHub connector, no claim uploaded. No newly closed F/S1 formula, no numerical coverage. G3 stays OPEN.
