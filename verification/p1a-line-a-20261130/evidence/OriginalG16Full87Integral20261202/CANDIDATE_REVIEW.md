# G16 original integral bridge — static review

Date: 2026-12-02. Review only; no compiler, kernel replay, or Git operation
was performed by the reviewer. The candidate was not modified.

## Reviewed candidate

- File: `P2OriginalSaving16Full87Integral.lean`
- Final reviewed SHA256: `d01d39860e4f5423873d56adab364b4b4d75f909729c2287ccef5e9f63e3ef1b`
- Final reviewed size: 3,342 bytes; computed Git blob
  `d88c248ac44cdbbd9cc07a02169f54cefc54fd3c`.
- Original candidate SHA256:
  `8dff8a91693096a856d4e24d1745604db142c3b71188473bf1c41869d68f9b27`.
- Source baseline: `ffa1886656a1bd9f47dde64fdddccabf60fbe898`
- Decision: **no substantive error found in the two proof candidates**.
  Ordinary elaboration, independent kernel acceptance, and source/object
  correspondence remain the responsibility of the separate validation run.

## Proof and source semantics

1. `original_cell_integral_eq_full87` uses the complete original source-row
   equivalence to identify the domains. It then compares the two integrands
   on that common source. The tuple from `source_selected_and_cap` is in
   the order selected set, new cap, comparison cap, so `hM` and `hR` are
   used in the correct direction. Both integrands become
   `4 * (M - R) / ((R - S) * (M - S) * product)`; the coordinate sum and
   product are the same `Fin 8` definitions. No change of measure, extra
   factor, endpoint estimate, or integrability assumption is introduced.

2. `original_region_integral_eq_full87_sum` reuses the accepted original
   `region_integral_eq_sum_cells`. After `symm`, `Finset.sum_bij` maps the
   `Fin 14` Full87 sum to the original AtlasCell sum. Its four obligations
   are supplied in the expected order: membership, injectivity,
   surjectivity, and equality of summands. The last `.symm` has the required
   direction. There is no second proof of disjointness or integral
   additivity.

3. `sourceCell i` is definitionally `.remaining (.ascending i)`.
   `atlasCell` enumerates the three early cells and eleven remaining cells
   bijectively. Their original source IDs are
   `0,1,2,3,4,5,6,8,9,10,11,12,13,14`. The radial seed at source ID 7 is not
   included, and no cell is counted twice.

The statements are the original actual integral identities. They do not
depend on a stage exponent, a quoted numerical floor, or a free lower-bound
hypothesis, and can be used by either stage without a second proof.

## Imports and scope

Each of the three direct imports supplies an API actually used:

- `P2OriginalSaving16Full87SourceBinding`: the complete source identity,
  cap identities, and the finite index bijection.
- `P2OriginalSaving16CellOwnership`: the existing whole-region integral
  decomposition.
- `P4AOriginalFull87SourcePrimeTests`: the existing actual `cellIntegral`
  definition used by the consumer.

The candidate does not import `P2OriginalSaving16OwnedIntegral`,
`P2OriginalSaving16OriginalArchive`, or
`P4AOriginalFull87ArchivedIntegralRows`. It does not introduce a dependency
on the 39,741-row G16 numerical certificate or the G19 numerical endpoint
through those modules. This static statement is not a replacement for a
complete compiled declaration-DAG audit. The finite source-row identity
in Full87SourceBinding is validated separately; the root-reported result
for its repaired source is recorded below.

## Provenance and acceptance boundary

The reviewed source-binding interface has Git blob
`520ae073a8a4615158dc638fc82f2affb58cb467`. The accepted CellOwnership overlay
has blob `10c5105aa6b74e8aab75136b811c128c649157a2`, SHA256
`40dcfbc5306607d2a7d5977356ae7f84d104a86b28d2f7302d0fdedbc14890c4`.

Root reports recovery of the accepted FourteenPhysicalAtlas source with
SHA256 `653455ade90cfcef969b5414efb47efe718d6e7c6da0b46d91247fd7227722bd`.
Those donor source bytes were not present in this local review directory
at review time, so this report does not independently certify their
source/object binding or compare their definitions with current main.

No preemptive proof change is recommended. The remaining implementation
checks are ordinary elaboration of `sum_bij` and definitional unfolding;
any concrete compiler diagnostic should receive a local repair.

Even if this bridge is accepted, the original G15 and G16 numerical lower
bounds remain separate obligations. This review grants no numerical-row
credit, original formula closure, or terminal density/counting closure.

## SourceBinding repair3 — static proof-only diff

The final local `P2OriginalSaving16Full87SourceBinding.lean` was compared
byte-for-byte with the original source at Git blob
`520ae073a8a4615158dc638fc82f2affb58cb467` (original SHA256
`912ccaa0086ae664a534ae7e9e2ae99d07026093029d4415b1f6d92939e24e86`).
Repair3 is 5,843 bytes, SHA256
`d7b92311cc7db8d4aa4c839ba8e7f97853d2eaa9ee57988e9414ac801f6fe714`,
with computed Git blob `53c688dbf3c27d7702a6b4a500ea9ce32c18b448`.

There are exactly two differences, both inside existing proof bodies:

1. `original_rows_exact` now uses `by decide +kernel` instead of
   `by decide`. Its full `Fin 14` by `Fin 96` by `Fin 9` statement and both
   rational row expressions are unchanged. Root separately checked the
   explicit kernel mode against the pinned Lean implementation. The diff
   introduces no `native_decide`, `unsafe`, axiom, or admitted proof.

2. `source_selected_and_cap` retains its original `norm_num` list and adds
   the following rewrite immediately afterwards:

   ```lean
   rw [Finset.sum_pair (f := t) (by decide : (0 : Fin 8) ≠ 7)]
   ```

   The rewrite changes the remaining sum over the two distinct original
   indices into `t 0 + t 7`, including when it occurs under `A`. The
   inequality is an explicit finite-index side condition. The selected
   set, cap definition, comparison cap, and theorem assumptions are
   unchanged. The earlier ineffective additions of `sum_insert` and
   `sum_singleton` are absent from this final diff.

All theorem headers, definitions, imports, and pre-existing resource
options remain unchanged; there are no other byte differences in the
source-binding module. The separate integral candidate has the one-name
qualification repair described below.

This is a static review of repair3, not a normal-build or independent-kernel
acceptance record. Root now reports that repair3 passed normal compilation
in 32.82 seconds and independent kernel checking in 50.22 seconds.
The restored CellOwnership module also passed normal compilation in
10.17 seconds and independent kernel checking in 25.49 seconds. These
timings are reported by root, not independently replayed by this reviewer;
their complete logs and receipts remain the separate validation record.

## Integral candidate name-resolution repair

The final integral candidate differs from the original candidate in
exactly one proof line:

```diff
-  rw [kernel, residual, hR, hM]
+  rw [kernel, P4AOriginalFull87EighthKernelControl.residual, hR, hM]
```

Reversing this one replacement reproduces the original candidate's SHA256
exactly. This resolves the reported ambiguity with `_root_.residual` and
selects the original Full87 residual definition intended by the proof.
Both theorem statements, all imports, definitions, source indices,
assumptions, and the second proof are byte-identical to the original
candidate. No substantive proof or source-semantics error was found in
this repair.

Root reports that only this final candidate is being rerun. Its complete
normal compilation, independent kernel check, seven-report axiom audit,
and declaration-DAG/source-correspondence results remain pending at this
review update. Any `sorryAx` emitted while elaborating the failed first
attempt belongs to that failed attempt and supplies no acceptance
evidence. Acceptance must identify the final source hash above and its
successful final receipts; this static review alone establishes none of
those runtime results.
