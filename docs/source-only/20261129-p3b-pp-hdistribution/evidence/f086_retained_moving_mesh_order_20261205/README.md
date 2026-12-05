# F043/F086 shared supplier: common-mesh W endpoint order

Follow-up (2026-12-06): the actual arithmetic specialization below has now
passed strict compilation, type/axiom/reference audit and kernel replay in
[the actual-mesh checkpoint](../f086_retained_moving_actual_mesh_20261206/README.md).
This file retains its original historical verification status. The subsequent
same-witness W grouping bridge remains explicitly uncompiled.

## Scope and result

Active target: Phase I `b = 3/4`, using the unchanged original shared B
analytic path. B baseline is `2a21dbe3fd9e694b357fde36d6ca27d1fbbe31c0` on
`codex/line-b-m001-actual-s1-20261201`.

This checkpoint proves one necessary geometric supplier and preserves one
explicitly uncompiled arithmetic specialization. It closes **0 original
frozen formulas, 0 Phase I terminal formulas, and 0 numerical certificate
IDs**. F043, F086, the retained moving long signed AP estimate, and hUpper
remain OPEN. No existing mathematical statement or numerical policy changes.

Verified root:
`ImbalancedChen.P5Z.U1011OriginalSameQSeed.retained_moving_W_common_mesh_inputs`

Source-only candidate:
`ImbalancedChen.P5Z.U1011OriginalSameQSeed.actual_retained_moving_W_mesh_inputs`

The candidate is deliberately stored under `candidate/ImbalancedChen/`,
outside the accepted source-supplier directory. Its Lean elaboration and
independent kernel replay have **not** run.

## Manuscript step and real consumer

Frozen source: `UyNewNas/chen-imbalanced-semiprimes`
`b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/coefficient-appendix.tex`, in particular the
ordered endpoint construction at lines 129-191 and the common half-open
alphabet at lines 193-216 (Git blob
`10f3e2efb2074a9b97148a5151956e1d450be13f`). The W program needs each late
slot to be at most the third original slot. It uses the fixed atom's upper
endpoints and does not select a grouping using a progression discrepancy.

Exact consumer:
`ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.retained_moving_W_beta_groups`
in `ImbalancedChen/P3BRetainedMovingEndpointGroups.lean` in this source archive.
Its explicit `hlo`, `hhi`, `hu2`, `hu10`, `hu32`, and `hvlate` inputs are
precisely the six conjunction components of the new result.
The eventual signed-sum consumer remains
`exists_cell_moving_retained_presieved_upper_long`, with the literal
`seedRetainedMovingPresievedLong` still on its right-hand side.

The existing `actual_W_cell_endpoint_inputs` cannot be applied directly:
its original `WholeCell` includes residual odd-cube hypotheses which are
not licensed for the two new marked primes. The accepted moving-square
adapter already handles the correct full-prefix square hypotheses; that
proof and the original W grouping algorithm are reused unchanged.

## What is proved

For front coordinates `x` and tail coordinates `y` in the SAME existing
`logPrimeMeshCell 0 1 m`, the common mesh preserves
`x 1 <= x 0`, `x 3 <= x 2`, and `y i <= x 2` at their upper endpoints.
The original box lower bounds remain valid, and each upper bound pays
exactly one mesh step, bounded by the consumer's padding. The mesh gives
nonnegativity of the third head endpoint. Equal labels and boundary points
are covered by the original half-open ownership; occurrences are unchanged.

Reuse: `logPrimeMeshPoint_mono`, `mem_logPrimeMeshCell`,
`logPrimeMeshHi_eq_lo_add_step`, and `logPrimeMeshLoHi_bounds`.
The scalar order argument stays local to the proof. There is no new mesh,
coefficient family, grouping program, rank envelope, or analytic estimate.

The arithmetic candidate uses the original `coordinates_strictAnti`,
`rational_parameters`, `cutoffExponent`, and an actual tail-prime bound
from `actual_retained_moving_rough_support`. It takes logs with `N > 1`
and uses `cutoffExponent <= B.lo 3 <= coordinates 3 <= coordinates 2`.
Its padding is to be instantiated by the existing
`endpointPadding wPolicy B eta`.

## Verification and limits

Pinned Lean 4.33.0-rc1 (compiler commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`), Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, goldbach
`09b97db5764ade1246bfb77206baa1b124760958`. All 11 dependency package
HEADs match the unchanged manifest.

- Strict new-module compilation: exit 0, 2.975 seconds.
- Full printed type and transitive axiom report: exit 0, 1.962 seconds.
- Independent `leanchecker --verbose`: exit 0, 2.408 seconds.
- Axioms: only `propext`, `Classical.choice`, `Quot.sound`.
- No new `axiom`, `sorry`, `admit`, `native_decide`, or `unsafe`.

Exact commands, logs, source/object SHA-256, source-only candidate hash,
and prerequisite build receipts are in `compiler/`. The two unchanged
project prerequisites were compiled in 4.233 and 4.181 seconds; this
recovery is not counted as new mathematical progress. Official pinned
Mathlib cache was reused, with no Mathlib source rebuild.

To reproduce after installing the pinned toolchain and dependency cache,
from the repository root, compile `LogPrimeBoxIntegral` and
`LogPrimeBoxMesh` if their matching objects are absent, then run:

```bash
lake env lean -j1 -DwarningAsError=true \
  --root=docs/source-only/20261129-p3b-pp-hdistribution \
  -o .lake/build/lib/lean/ImbalancedChen/P3BRetainedMovingMeshOrder.olean \
  -i .lake/build/lib/lean/ImbalancedChen/P3BRetainedMovingMeshOrder.ilean \
  docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BRetainedMovingMeshOrder.lean
lake env lean -j1 -DwarningAsError=true \
  docs/source-only/20261129-p3b-pp-hdistribution/evidence/f086_retained_moving_mesh_order_20261205/compiler/AuditRetainedMovingMeshOrder.lean
lake env leanchecker --verbose ImbalancedChen.P3BRetainedMovingMeshOrder
```

The full arithmetic specialization was not compiled. The pinned source
import inventory contains 936 project/Goldbach modules in its union,
with 934 corresponding local object files absent at the inventory time.
That is an import-graph resource measurement, **not** a declaration proof
DAG or 934 mathematical gaps. Source resolution follows the configured
canonical Lake roots; unrelated `research/` snapshots are excluded.
Cloud compiler entries returned tunnel HTTP 429, including the P3 retry.
No large import-cone rebuild or unrelated source repair was started.

No full F043/F086 consumer build, no terminal proof/value DAG audit, and
no actual signed AP bound are claimed. New objects are retained locally.
Release upload was unavailable (no connected upload operation and `gh`
not authenticated); this checkpoint does not claim durable object recovery.
The manifest and logs alone are not an object archive.

## Terminal delta and next exact action

| Field | Before / after |
| --- | --- |
| Active phase/root | S1 b=3/4; shared F043 to actual F086 retained moving long sum |
| Required local ancestor | Common fine upper endpoints must satisfy the original W head/order/padding inputs |
| Accepted reuse | Original LogPrimeBoxMesh, source square gates, original selected/W grouping roots |
| New verified progress | Common-mesh geometric implication, including all six stated inputs |
| Actual arithmetic instantiation | Written and mathematically reviewed, still SOURCE_ONLY |
| New finite coverage | 0 |
| Root blockers before/after | Actual same-witness instantiation, retained-mask box separation/crossing-wall payment, uniform rank/mesh choice, fixed-group F041 tensor application; all remain unclosed at the actual consumer |
| Root closed? | No; original formula closures 0, Phase I terminal closures 0 |

Next: recover the matching accepted dependency objects for the actual
specialization and check that candidate, then connect it to the SAME
`e,d` witness and the existing fine-endpoint gates/group roots. Do not
combine unrelated existential choices from `actual_retained_moving_rough_support`
and `actual_retained_moving_fine_endpoint_gates`. Either keep the support
witness through the joint proof or recover its tail-prime bound for the
specific `d` returned by the fine gates.

Reuse-first decision: the old WholeCell provider has an inapplicable
odd-cube premise; duplicating the W program or changing the moving
coefficient is unnecessary. This small geometric adapter costs one new
module and the measured checks above. Remaining full integration cost is
unknown until exact object restoration; no invented runtime estimate.
The original F041 classical-input boundary, Full87 non-Brun complement,
all accepted prior receipts, and Phase II scope remain unchanged.
