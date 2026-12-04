# F031 root 08: RLRRLLRLL integral checkpoint

**New closed frozen manuscript formulas: 0. New closed Stage I variants: 0. F031 remains OPEN.**

This checkpoint continues the original F031 compact integral certificate shared by the active Stage I target (b = 3/4) and the frozen Stage II target. It preserves the original upper bound, source tree, split rule, numerical inputs and proof suppliers.

## Accepted original subtree

The exact Lean endpoint is:

    ImbalancedChen.P2OriginalCompactForestRoot08BundledRLRRLLRLLIntegral.original_root08_rlrrllrll_integral_le_q80

It proves the integral of the original compact kernel over the actual root-08 path RLRRLLRLL is at most:

    315087593307136077056 / 2^80

The original zero-based preorder leaf range is **141157–148072**, inclusive: **6,916** leaves. The 72 original subtree certificates are continuous, have the same frozen inputs, and their integer upper bounds sum to the displayed numerator.

| Measure | Before | After | New |
| --- | ---: | ---: | ---: |
| Root 08 verified numerical bundles | 227 / 1270 | 239 / 1270 | 12 |
| Globally accepted original integral leaves | 237647 / 2000021 | 244563 / 2000021 | 6916 |
| Complete original roots | 19 / 21 | 19 / 21 | 0 |
| Closed original F formulas | — | — | 0 |

Bundles **227–238** newly certify **7,124** numerical leaves, 141282–148405. The integral reuses 125 numerical leaves from Bundle226. The final batch includes 333 leaves at 148073–148405 outside this subtree. These are numerical certificates only at this checkpoint:

    125 reused + 7124 new numerical − 333 outside = 6916 new integral leaves

The old and new integral ID sets are disjoint. The cumulative accepted intervals are now 0–148072, 767269–835295, 1932449–1932451, and 1971561–2000020.

## Verification and reuse

Pinned source baseline: **3a0b412c5a78d270207c5464e266c2a2c047460c**.
Incoming publication branch: **codex/p1a-line-a-20261130 @ c46bc4d028cb5d8694135a6b4b50e0695ad83b44**.
Lean: **4.33.0-rc1**, commit **62eed1db4d67327ec8120be05f1a1b0847d74561**.
Mathlib: **e4c91783ca8e6a7c693ae624ade32fd22d4e43c1**.

All **15 new modules** passed strict normal compilation and independent leanchecker replay: twelve numerical bundles, Assembly270867, the integral endpoint, and its dependency audit. Bundle226 was reused from its verified receipt, not recompiled or counted as fresh proof work.

The actual commands are the existing replay_rate.sh procedure: lean with warningAsError=true, the pinned import environment and output object, followed by leanchecker -v for that exact module. The full source/object hashes, normal logs and independent kernel logs are included. The new source screen found no axiom, sorry, admit, native_decide or unsafe. The terminal transitive axiom set is exactly **Classical.choice, Quot.sound, propext**.

The endpoint audit checks **79 dependency edges** and reaches all **72** required original subtree providers. Existing generic Q80 readers, widths, finite checker, SourceTree assembly, geometry propagation, tree_root_integral_upper, and val_mono are reused. No new checker, weaker bound, budget variant or alternate integral framework is introduced.

| New final module | Strict seconds | Kernel seconds |
| --- | ---: | ---: |
| Assembly270867 | 32.957 | 10.805 |
| RLRRLLRLLIntegral | 4.505 | 9.964 |
| RLRRLLRLLIntegralAudit | 3.993 | 10.101 |

All 15 fresh normal builds total 1247.182 process-seconds; fresh kernel replays total 1209.158 process-seconds. With two numerical workers, the task used 1348.431 wall-seconds and peaked at 13249626112 bytes (12.34 GiB). This is targeted overlay verification, not a new whole-project clean build.

**Reuse-first decision:** complete the next original subtree using accepted generic suppliers and the already-paid Bundle226. The measured work above is necessary new finite certification and the original integral instance; no migration or reduced-budget rewrite was needed. Unchanged scalar budgets and higher-level consumers were not recompiled.

## Source and evidence package

[Source and evidence archive](F031-root08-RLRRLLRLL-sources-and-evidence.tar.gz)

- SHA-256: **30394d25d9dab9a2c6f2cd0201fde17274f747871d49bc09c1e3b717d4dadc79**
- Size: **597434 bytes**
- **101** manifest payload files, plus the manifest itself.
- Contains all 15 new accepted Lean sources, one reused integral supplier source, exact frozen input crosscheck, per-module verification logs and receipts, the original continuation scripts, the local cache archiver, restoration procedure and restoration evidence.
- Every package member was verified in P4 and again after transfer into a separate local directory.

This Git archive contains source and evidence. The actual compiled objects are in the separate 19 local cache archives described in SUMMARY.json.

## Cache restoration and publication boundary

An isolated restoration check verified all **19** local compiled-cache archives and **3817** latest manifest members, including **742** distinct accepted compiled objects. The small Lean probe imports the recovered Audit and Integral objects; lean --deps confirms both target paths come from the restore directory. The recovered terminal's axiom set is unchanged.

Status: **VERIFIED_RESTORE_IMPORT_WITH_COMPATIBLE_EXTERNAL_BASE**.

The restore uses the pinned Lean/Mathlib and compatible project imports already present on P4. Unarchived project modules are explicitly mapped from that base and recorded as external; 3159 support-file links are inventory, not a count of necessary proof declarations. This is not full standalone environment recovery and is not a fresh replay of all cached proofs.

**GitHub Release object upload remains blocked:** the available GitHub connector has no Release write operation, and GitHub CLI is not authenticated on P4 or in the local workspace. No successful Release upload is claimed. All original object archives remain preserved on P4.

## Actual terminal delta and next necessary action

The real F031 compact consumer remains:

    P4AOriginalFourPositiveEndpoints.actual_compact_third_le_original_slot

Its exact compact target is actualCompactThird ≤ 144590669409566793572719 / 2^80. The remaining finite cut is: finish original roots **8 and 12**, assemble the complete 21-root SourceForest and upper sum, then instantiate and verify the actual compact consumer. The source-only global consumer is not promoted by this local checkpoint.

F032-S1 actual retained gains and F037-S1 actual same-rho density remain OPEN. Existing F036-S1 scalar receipts are preserved and not re-proved here.

Next original assembly: **284698**, leaf range **148073–153846** (5774 leaves), planned original upper numerator **293792557962022771739** over 2^80. Reuse the 333 already-certified leaves from Bundle238; missing numerical bundles are **239–248**. This next subtree is not claimed compiled or accepted in this checkpoint.
