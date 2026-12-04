# F031 root08: accepted original subtree RLRRLLRLR

This mainline A continuation accepts only original leaves **148073–153846** (5,774 leaves), using **Assembly284698** and its 57 complete original subtrees.

The actual `compactKernel` integral over the fixed original box is at most **293792557962022771739 / 2^80**. The public endpoint is `ImbalancedChen.P2OriginalCompactForestRoot08BundledRLRRLLRLRIntegral.original_root08_rlrrllrlr_integral_le_q80`. The endpoint consumes the original SourceTree, actual original-path geometry, and the existing `tree_root_integral_upper` theorem.

## Verified delta

| Measure | Before | After |
| --- | ---: | ---: |
| Root08 numeric batches | 239/1270 | 249/1270 |
| Unique accepted original integral leaves | 244563/2000021 | 250337/2000021 |
| Complete original roots | 19/21 | 19/21 |
| New original formula closures | 0 | 0 |

Bundle238 contributes 333 previously accepted numeric leaves. Bundles239–248 contribute 5,825 new numeric leaves. The last 384 leaves of Bundle248 lie outside this integral; they are numeric-only. Therefore **333 + 5825 - 384 = 5774**.

Exactly **13 fresh modules** passed strict normal Lean compilation and independent `leanchecker`: 10 numeric batches, one original assembly, one actual integral endpoint, and one dependency audit. Bundle238 is reused and excluded from fresh timings. The audit checks all **57** original subtree paths and **64** dependency edges. Terminal axioms are only `Classical.choice`, `Quot.sound`, and `propext`. The reused root integral source hash is unchanged.

## Preserved scope and remaining blocker

F031, F032-S1 and F037-S1 remain **OPEN**. The actual global compact consumer still needs complete original root08/root12 coverage and the full forest aggregation. This local acceptance does not close a full root or change the original formula, root definitions, original inputs, or global theorem.

The next existing combination is **Assembly296246**, leaves **153847–162947**, 9,101 leaves. Its path `RLRRLLRRL` is inferred from the fixed plan and must be confirmed by the existing frozen-topology preparation. No next-target compilation was started. Assembly296245 is not an existing module in the plan.

## Source and object evidence

Pinned source baseline: `3a0b412c5a78d270207c5464e266c2a2c047460c`. Publication parent: `295f7190687fe054b624dd1119e02a4d86334647`. Lean and dependency pins are in SUMMARY.json. The source/evidence tarball contains the 13 accepted source modules, reused boundary/root-integral sources, receipts, strict/kernel logs, frozen-input crosscheck, dependency audit, and recovery evidence.

The **24 separate object archives** contain **755** accepted `.olean` objects in total. Their hashes, members, and actual restored endpoint import were checked in a compatible environment. Compatible external project imports and Lean/Mathlib are still required; this is not a standalone full-project recovery. No old expensive proof was rebuilt for this recovery check.

The compiled-object archives remain preserved on P4. GitHub Release upload remains blocked by the absent Release-write tool and unauthenticated GitHub CLI. The repository tarball is a **source/evidence checkpoint**, not a substitute for the compiled-object archives.

Fresh strict time sum: **1061.133 s**. Fresh independent kernel time sum: **1080.524 s**. These are per-module sums, not overall elapsed time. All numeric work used two workers.
