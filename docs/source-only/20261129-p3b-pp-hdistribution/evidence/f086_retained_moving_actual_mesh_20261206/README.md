# F043/F086 shared B supplier: actual retained moving W mesh inputs

## Result and scope

This checkpoint verifies one necessary actual arithmetic/geometric supplier on
the original mainline B, Phase I `b = 3/4`. Its parent publication is
`d6a97e03ca4ffafe3348880ada48ae406c4f2bcf` on
`codex/line-b-m001-actual-s1-20261201`.

Newly verified root:
`ImbalancedChen.P5Z.U1011OriginalSameQSeed.actual_retained_moving_W_mesh_inputs`.

This promotes the arithmetic specialization that the preceding checkpoint
explicitly left SOURCE_ONLY. Relative to that candidate, the theorem statement
and proof body are unchanged; only its introductory status comment changed.
The new source is in the archive's `ImbalancedChen/` supplier directory.

The same-witness W grouping bridge,
`actual_retained_moving_W_fixed_mesh_groups`, remains
**SOURCE_ONLY / UNCOMPILED / NOT_ROOT_ACCEPTED** under `candidate/ImbalancedChen/`.
Its source review and dependency inventory are not compilation evidence.

Original frozen formula closures, Phase I terminal closures, and new numerical
certificate coverage are all **0**. F043, F086, the actual retained moving long
signed AP estimate, and hUpper remain OPEN. No Phase II obligation is added.

## Exact mathematical increment

The original actual tuple belongs to `jointSelector N E` and its original
logarithmic coordinates belong to the valid eligible W box. For the literal
tail supplied by the actual consumer, primality and the original rough cutoff
give the logarithmic bound

```text
log(q) / log(N) < cutoffExponent wPolicy B eta
                    <= B.lo 3 <= coordinates N t 3 <= coordinates N t 2.
```

The proof uses `N > 1`, the existing `coordinates_strictAnti`, and the original
`rational_parameters` fact `xi > 0`. It then applies the previously verified
`retained_moving_W_common_mesh_inputs` to the same front/tail mesh labels.
For their existing upper endpoints `u,v`, the conclusion is exactly:

```text
(forall i, B.lo i <= u i) and
(forall i, u i <= B.hi i + padding) and
0 <= u 2 and u 1 <= u 0 and u 3 <= u 2 and
(forall i, v i <= u 2).
```

The mesh is still `logPrimeMeshCell 0 1 m`, and one original mesh step is
bounded by the supplied padding. Equal labels and the original half-open
boundary ownership remain valid. No tail occurrence, coefficient, cutoff,
endpoint definition, grouping algorithm, or numerical policy is replaced.

At the intended retained moving consumer the tail remains literally
`[q.2, q.1] ++ d.primeFactorsList.reverse`, and padding is the existing
`endpointPadding wPolicy B eta`. The generic tail hypothesis is still explicit
in this supplier; its same-witness discharge is part of the uncompiled bridge.

## Manuscript and actual consumer

Frozen source: `UyNewNas/chen-imbalanced-semiprimes`, commit
`b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/coefficient-appendix.tex`, blob
`10f3e2efb2074a9b97148a5151956e1d450be13f`. The target is the original W ordered
endpoint construction and common half-open alphabet.

The six conjunction components supply the explicit `hlo`, `hhi`, `hu2`,
`hu10`, `hu32`, and `hvlate` arguments of
`ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.retained_moving_W_beta_groups`.
The eventual analytic consumer is still
`exists_cell_moving_retained_presieved_upper_long`, with the literal
`seedRetainedMovingPresievedLong` on its right-hand side.

The uncompiled bridge calls `actual_retained_moving_fine_endpoint_gates`
once and retains its same `e,d` witness, `k = e*d`, `e < N^beta`, and original
coefficient equality. It is intended to supply the original occurrence
permutation and W group bounds, with the full `N^beta` in group three and
exponents `1 - 3*delta`, `2 - 3*delta`, `2 - 4*delta`. Its original cap,
square level and mesh-margin premises are retained. None of those bridge
conclusions is newly accepted by this checkpoint.

## Verification actually executed

Pinned Lean 4.33.0-rc1, compiler commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`; Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`; goldbach
`09b97db5764ade1246bfb77206baa1b124760958`. All 11 package revisions match the
unchanged manifest.

| Check | Result | Elapsed seconds |
| --- | --- | ---: |
| Actual adapter, `-j1 -DwarningAsError=true` | exit 0; empty compilation log | 31.748 |
| Full type, axioms and actual declaration-reference audit | exit 0 | 34.181 |
| Separate `leanchecker --verbose` process for the adapter | exit 0 | 24.540 |
| Reused `FinitePrimeGeometryCore` kernel replay | exit 0 | 8.799 |
| Runtime-compatible `FirstExitFrontierTupleReindex` replay | exit 0 | 28.708 |

The audit prints the actual coordinate definitions and the complete theorem
type. Its raw kernel-environment traversal visits **17,158** distinct type/value
references, with **0 unresolved constants**. Both the ordinary axiom report
and that raw traversal contain only `propext`, `Classical.choice`, `Quot.sound`.
No new `axiom`, `sorry`, `admit`, `native_decide`, or `unsafe` is introduced.

The actual `actualPrimeTupleLog`, `coordinates_strictAnti`,
`rational_parameters`, and verified common-mesh root are present in that
declaration graph. `firstExitNextSelectionCandidates` is absent. Thus the
runtime compatibility module below is an import-environment prerequisite,
not a declaration dependency of the new theorem.

Exact commands, complete logs, exit codes, source/object hashes and the audit
script are in `compiler/`. `SOURCE_OBJECT_MANIFEST.json` binds the audited
script as well as the supplier. The receipt field `lean_path_sha256` hashes
the actual stripped environment value; the raw path-file hash, which includes
its terminal newline, is recorded separately in the aggregate manifest.

The first extra geometry replay did not locate the symlinked object because
Lean's module-name enumeration canonicalizes real paths. Appending the already
restored G19 real object root after every original namespace root fixed that
enumeration. The target bytes and all earlier namespace selections were
unchanged. The failed attempt, diagnosed path adjustment and successful retry
are retained separately. This was not a theorem or kernel rejection.

These are separate Lean-kernel replays of the listed modules, not an external
kernel implementation or a replay of every restored dependency.

## Recovered environment and evidence limits

The required missing adapter dependencies are now **275 / 275** compiled:
180 `MathlibNt` and 95 `ImbalancedChen`. Three environment supplements bring
the successful baseline count to **278**: the pinned `Architect` root and two
G19-manifest-bound source modules. All 278 have source/object bindings and an
actual binary direct-import scan resolving their imported object/facet hashes.
These 278 baseline bindings do not include the separately verified new adapter.

Source origins are 94 byte-identical current-B modules, 181 pinned package
modules, one current-B runtime compatibility patch, and two G19 source modules.
The unique patch unfolds the induction hypothesis in one existing private
`FirstExitFrontierTupleReindex` proof. The original tracked file, theorem
types, definitions and declaration ownership are unchanged. Patch bytes and
source hashes are under `recovery/`; its compiled object was separately replayed.

The older G19 subset contains 670 restored shared objects. All 123 transport
parts were hash-checked; 155 relevant project source files match its source
manifest, including 140 byte-identical current-B files and 15 archived variants.
Their original individual source-to-object build receipts are absent. Archive
checksums, source identity and matching import headers do not replace those
receipts. The current compilation receipts and explicit replays above are
reported separately; G19 numerical PASS records provide no B proof credit.

Existing dependencies use their project default warning mode, while the new
supplier and audit use warnings-as-errors. The official pinned Mathlib cache
is reused; Mathlib source and dependency revisions are unchanged. Environment
recovery itself contributes zero mathematical or finite-certificate closures.

The incremental runtime checkpoint contains actual compiled artifacts, the
three previously verified local bases, logs, source origins, import bindings,
compatibility patches and the exact historical donor selection. Its hash and
restore-import receipt are under `recovery/`. It requires the listed G19 and
official pinned base caches; it is not a self-contained toolchain distribution.
Among the 278 new baseline modules, only the pinned `Architect` root replaces
a differing archived object. The previously verified `LogPrimeBoxIntegral`
and `LogPrimeBoxMesh` bases also replace their older G19 counterparts. All
three replacements have explicit old and new hashes in the archive manifest.

The plugin's preferred **GitHub Release object-upload gate remains unmet**:
this session exposes no release-upload operation and the CLI lacks GitHub
credentials. The separately saved runtime archive and successful restoration
test do not claim a GitHub Release upload. No usable local objects were deleted.

## W continuation cost and terminal delta

The actual post-adapter import cut for the same-witness W bridge is **627**
missing objects: 360 `ImbalancedChen`, 267 `MathlibNt`. The fine-endpoint
supplier contributes 591, the existing grouping supplier 79, their overlap is
44, and the candidate root contributes one. This is an object recovery/build
inventory, not 627 mathematical gaps or additional proof scope.

`w_bridge_cut_summary.json` and the hash-verified compressed dependency cut
record that boundary. Historical C source selection stays at the old B-used
commits and compatibility patch. Newer C chains and the old `2 - 2*delta`
third-group bound are not substituted for the required W `2 - 4*delta` bound.
No W627 compilation was started in this checkpoint.

| Field | Before | After |
| --- | --- | --- |
| Actual W common-mesh supplier | SOURCE_ONLY | Strict compile, type/axiom/reference audit, kernel replay passed |
| Same-witness W grouping bridge | Unverified integration | Reviewed candidate; still UNCOMPILED / NOT_ROOT_ACCEPTED |
| Actual retained-mask constancy/separation and crossing-wall payment | Open | Open |
| Uniform rank/mesh choice and fixed-group F041 tensor application | Open | Open |
| Actual signed aggregation and hUpper | Open | Open |
| Original formula / Phase I terminal / finite certificate closures | 0 new | 0 new |

Next indispensable consumer: restore the recorded matching W supplier objects
and check the existing same-witness bridge, keeping its original `e,d`, literal
tail, coefficient and endpoints. No second existential decomposition or assumed
witness uniqueness may replace that connection. The original F041 registered
classical-input boundary and Full87 non-Brun complement remain unchanged.
