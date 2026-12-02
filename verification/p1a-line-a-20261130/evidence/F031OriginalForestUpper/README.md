# F031: certified upper readers and fourteen original root trees

**New closed frozen manuscript formulas: 0. F031 remains OPEN.**

This change supplies actual finite certificates for the calibrated 2026-11-06
manuscript. It does not change the formula, original numerical records, upper
numerator, source split rule, or final scalar budget. The incoming source commit
is `de87ba29ee434c60d25ccca485e742a13ec88b53` on
`UyNewNas/goldbach-formalization`, branch `codex/p1a-line-a-20261130`.

## Exact target and consumer

```lean
P4AAll22ActualCompactPositiveBindingSourceOnly.actualCompactThird ≤
  (144590669409566793572719 / 2^80 : ℝ)
```

The frozen formula lock is `docs/FORMULA_LOCK_1106.md` at
`e139be53476233d7e0c41ca452fbce04f9b2045c`. The manuscript is the
[numerical appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex).

The existing consumer is
`P4AOriginalFourPositiveEndpoints.actual_compact_third_le_original_slot`.
Its remaining compact supplier can be obtained from the existing
`P2OriginalCompactQ80CompleteSoundnessSourceOnly.forest_integral_enclosure`
once this finite statement is supplied:

```lean
∃ forest : SourceForest enclose initialSeeds,
  upperSum (entries forest) ≤ 144590669409566793572719
```

No historical queue order, full `CachedRun`, or lower-endpoint equality is
required for this upper-only cut. The existing `P2OriginalCertificateBudgetAssembly`
already supplies the strict final rational comparison using these four slots:

```text
2000 / 299
7179974843999672947 / 2^73
144590669409566793572719 / 2^80
319683857488126290909150567 / 2^111   (Tnew, exactly once)
```

The compact inequality is non-strict. Strictness belongs to that existing final
scalar comparison. Neither the old fixedUpper nor an additional tail charge is
introduced here.

## Accepted finite coverage

All counts below refer to original zero-based preorder leaf IDs. They do not
count modules or verification batches as mathematical formulas.

| Accepted part | Unique leaves | Structural result |
| --- | ---: | --- |
| Original root 7 | 133 | Complete original `SourceTree` upper witness |
| Roots 0,1,2,3,5,9,13,15,16,17,18,19,20 | 632 | Thirteen complete original `SourceTree` upper witnesses |
| Root 12 subtree at IDs 1932449..1932451 | 3 | Complete actual subtree, not complete root 12 |
| Total | 768 | 765 leaves in fourteen complete roots, plus the separate three-leaf subtree |

These 768 leaves comprise 326 positive-upper and 442 zero-upper leaves. The
incoming baseline had already certified leaf 1932451. The net new unique
numeric coverage is therefore **767**, not 768 or 769. Every selected upper
payment is tied to the original `(enclose box).upper` by a checked theorem.

Root 7 reuses the accepted 128-leaf right subtree at IDs 5598..5725; only the
five left leaves 5593..5597 are newly supplied to its parent split. The fourteen
complete roots have aggregate upper payment **2758249889166763358**. This is a
partial-root sum and is not the full compact numerator.

The original forest has 2000021 terminal leaves. **1999253 leaves remain outside
the current accepted finite coverage.** Root counts are not a measure of leaf
or numerical workload: the seven incomplete roots contain almost all leaves.

## Accepted suppliers and exact proof path

`P2OriginalCompactQ80CertifiedReader.certifiedReader_eq` reuses all 640 accepted
node blocks and proves a total equality to the original `sourceTable`. It
handles the constant prefix with its existing identity, then routes a query
through a balanced tree to at most one 256-node block. No node recurrence or
node certificate is repeated.

`P2OriginalCompactQ80CertifiedWidth.certifiedWidth_eq` reuses all 2366 accepted
logarithmic-width equalities. Its balanced reader is globally equal to the
original `logarithmicWidth`; unmatched keys use the original function. No log
input or log arithmetic certificate is repeated.

`P2OriginalCompactQ80LeafUpperCertificate.WithWidth.upper_eq` identifies the
upper-only computation with the original full interpreter's upper projection.
It retains all original rounding, early returns, Jensen alternatives and
symmetric-half charging. `checked_batch` consumes the two proved function
equalities and a finite kernel check, producing

```lean
∀ row ∈ rows, (enclose row.1).upper ≤ row.2
```

The already existing `SourceTree` and `SourceForest` are used directly.
`P2OriginalCompactForestUpperAssembly.leaf_upper`, `split_upper` and `cons_upper`
compose upper payments. Every split checks the original width guard and both
literal `sourceLeft` / `sourceRight` boxes. No alternative tree, interpreter,
analytic envelope, endpoint premise or new axiom is substituted.

The new public complete-root providers are
`P2OriginalCompactForestRoot07.source_tree_upper` and
`P2OriginalCompactForestSmallRoots.RootNN.source_tree_upper` for the other
thirteen root IDs above. None has a caller-supplied numerical bound premise.

## Verification evidence

**16 exact source modules passed normal Lean compilation and independent
leanchecker replay.** The evidence contains **60 individual axiom reports**.
Their union is exactly `propext`, `Classical.choice`, and `Quot.sound`; it contains
no `sorryAx` or native-computation axiom. The sources introduce no `sorry`,
`admit`, `axiom`, `native_decide`, or `unsafe` declarations or proof steps.

Pinned environment:

```text
Lean 4.33.0-rc1
Lean commit 62eed1db4d67327ec8120be05f1a1b0847d74561
Mathlib commit e4c91783ca8e6a7c693ae624ade32fd22d4e43c1
Manifest SHA256 951d5f6dcfce202878cd5b103157bd0ceba69510955db6e11db4183fd866a911
```

Every normal invocation used `-DwarningAsError=true`. Every accepted module was
then replayed by `leanchecker --verbose` against the recorded overlay/import
paths. The exact commands, source/olean hashes, exit codes, elapsed times,
axiom lists and log hashes are in `VALIDATION_SUMMARY.json`. Full normal and
kernel output is preserved in `F031_FOREST_UPPER_VALIDATION.json.gz`.

| Targeted stage | Normal seconds | Independent kernel seconds |
| --- | ---: | ---: |
| 128 actual leaf upper bounds | 19.608 | 37.353 |
| 128-leaf structural subtree | 42.003 | 22.061 |
| Complete original root 7 | 4.383 | 18.205 |
| Other 632 leaf upper bounds | 21.608 | 34.473 |
| Other thirteen complete roots | 226.410 | 34.588 |

The 128-leaf numerical proof uses `decide +kernel`. This is a kernel-checked
proof, not `native_decide`. The earlier `rfl` attempt failed at elaboration;
an independent single-leaf reconstruction and a diagnostic 128-row runtime
comparison found no numerical discrepancy. Diagnostic evaluation was not
accepted as proof. The successful exact-source kernel replay is the gate.

The initial single-context 128-leaf structural proof reached its 240-second
normal-build limit. The accepted source instead proves twelve actual subtrees
of at most sixteen leaves and combines them through eleven original splits.
The public theorem, numerical suppliers, coordinate data and budgets are
unchanged. The thirteen-root file likewise uses bounded proof contexts.

Earlier array-reader and unpartitioned-reader experiments are superseded and
are not published as additional canonical providers. The unrun 512/1024-leaf
pilot selections in the input manifest are not counted as accepted coverage.

## Terminal delta

| Field | Result |
| --- | --- |
| Goal | F031 exact original compact upper endpoint above |
| Real consumer | Existing `actual_compact_third_le_original_slot`, followed by the existing four-slot scalar assembly |
| Missing cut before | Concrete complete source forest, actual finite leaf upper payments, complete upper-sum bound, final compact supplier instantiation |
| Reused accepted suppliers | 640 node blocks, 2366 log widths, original interpreter soundness, original split/forest integral identity, final scalar and Tnew |
| Newly verified necessary suppliers | Global node/width readers, exact upper projection, finite upper checker and actual tree upper composition |
| New unique certified coverage | 767 leaves; total accepted 768, including fourteen complete roots and a three-leaf subtree |
| Missing cut after | Complete remaining roots 4,6,8,10,11,12,14; full 21-root upper sum; actual compact endpoint consumer instantiation |
| Root closed? | No. F031 OPEN; new frozen formulas closed = 0 |
| Next indispensable action | Reuse these accepted providers to certify disjoint actual subtrees of the remaining original roots, then assemble the exact complete forest and numerator |

## Files and continuation

`INDEPENDENT_REVIEW.md` records the separate source, topology, byte-bound and
consumer audit. `TERMINAL_DELTA.json` records unique IDs and the outstanding cut.
The compressed selection manifests preserve their original hashes; the larger
original forest candidate remains the previously published/recovered input.
Generation scripts are included for provenance in their original work-directory
layout. Building the committed Lean modules consumes their committed literals
and previously accepted imports; it does not require running the producer.

Resume from these exact accepted hashes. Do not regenerate the original
two-million-split run, reprove the 640 node blocks or 2366 widths, repeat these
768 leaf certificates, or add a new generic checker. Complete the remaining
original tree instances and the existing consumer.
