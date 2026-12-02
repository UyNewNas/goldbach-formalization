# F031: original forest recovery and exact logarithmic-width inputs

## Status and exact manuscript target

**New closed frozen manuscript formulas: 0. F031 remains OPEN.**

This is necessary certificate work for the calibrated 2026-11-06 formula F031.
Its missing compact endpoint is exactly

```lean
P4AAll22ActualCompactPositiveBindingSourceOnly.actualCompactThird ≤
  (144590669409566793572719 / 2^80 : ℝ)
```

The four original upper slots remain

```text
2000/299
7179974843999672947/2^73
144590669409566793572719/2^80
319683857488126290909150567/2^111  (Tnew, exactly once)
```

The existing `P2OriginalCertificateBudgetAssembly.lean` already proves the
strict final rational scalar bound. No scalar or compact numerator is changed
here. The recovered compact upper sum equals its historical numerator; the
remaining compact inequality is non-strict. Strictness belongs to the existing
final scalar comparison.

Source baseline: `UyNewNas/goldbach-formalization` at
`2aa14f9f129e10a39e957692e92a603c77ec9dd0`, branch
`codex/p1a-line-a-20261130`.

Manuscript: [frozen numerical appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex).
Formula calibration: `docs/FORMULA_LOCK_1106.md` at
`e139be53476233d7e0c41ca452fbce04f9b2045c` on the `short` branch of
`UyNewNas/goldbach-formalization`.

## What was recovered, and what was formally accepted

| Item | Exact coverage | Acceptance boundary |
| --- | ---: | --- |
| Original forest candidate | 21 roots; 2,000,000 splits; 2,000,021 leaves | Python recovery and independent data review; not yet a concrete Lean `SourceForest` |
| Original terminal leaves | 1,852,040 positive-upper and 147,981 zero-upper leaves | Complete candidate records, including leaves absent from the active heap |
| Unique original x/y logarithmic widths | 2,366 / 2,366 | Exact Lean equalities; all normal builds, independent kernel replays and individual axiom audits passed |
| One actual final-data box | Preorder leaf 1,932,451 | Exact source `enclose` arithmetic accepted in Lean; complete-forest membership remains data-side |
| Full compact endpoint | Not closed | Remaining forest binding, leaf arithmetic and exact sum below |

The exporter checks the immutable producer and arithmetic source hashes. Its
five observation hooks only record table nodes, initial/final leaves and splits;
they do not change arithmetic, queue order, serials, split selection or stopping
conditions. The original arguments are:

```text
--target 6809/1000 --max-splits 2000000
--table-mesh 16384 --table-maximum 12 --first-terms 20
```

All non-time numeric fields of the recovered aggregate equal the frozen
artifact. Reconstruction consumes every split and every terminal record exactly
once, follows the original relative-width axis (including tie order), uses the
original integer midpoint, and reaches maximum depth 29. The integer totals are

```text
lower = 131895333593769925141550
upper = 144590669409566793572719
```

Every one of the 147,981 zero-upper terminal records satisfies the original
`outside` early exit in the independently reviewed data. The 1,852,040 positive
records request 3,704,080 x/y widths, with 2,366 unique `(lo, hi)` pairs and 4,722
unique integer log-point arguments. These data-coverage checks do not replace
Lean forest-membership or universal lookup certificates.

## Exact accepted Lean sources

`ImbalancedChen/P2OriginalCompactQ80FinalLeaf1932451.lean` proves

```lean
enclose box = ⟨0, 11795059250834190⟩
```

for the original integer-coordinate box

```text
x = [155109949440, 155835432960]
y = [122825932800, 123188674560]
z = [67696066560, 67947724800]
```

The data locator is root 12, root path `RRLLRLLRRLLRRLRRLLLLRRR`, terminal stream
record 148,088, preorder leaf 1,932,451 and preorder bit 3,864,901. All indices are
zero-based. This locator is not claimed as a completed Lean forest binding.

The 20 `ImbalancedChen/P2OriginalCompactQ80LogWidths*.lean` modules prove
`w0000_exact` through `w2365_exact`, each with its actual integer endpoints and
original Q80 lower/upper result. IDs are lexicographically ordered integer
`(lo, hi)` pairs. Every declaration appears once in the source and once in its
individual `#print axioms` audit. Widths 1679 and 2330 directly reuse the final
leaf's `logY_exact` and `logX_exact`. The other 2,364 proofs use the existing
rational-point constructor, canonical rational numerator/denominator facts and
the original `logI` implementation. No new logarithm soundness layer is added.

Previously accepted original Q80 nodes and lookup blocks are reused. No
`axiom`, `sorry`, `admit`, `native_decide` or `unsafe` is introduced. The audited
axiom union is exactly `propext`, `Classical.choice`, `Quot.sound`.

## Verification evidence

Pinned compiler: Lean 4.33.0-rc1, commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`.
Mathlib revision: `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
Mathlib manifest SHA256:
`951d5f6dcfce202878cd5b103157bd0ceba69510955db6e11db4183fd866a911`.

| Scope | P1 job | Result |
| --- | --- | --- |
| Final leaf | `job_9a6d1cc107c64c79b0e1bdf81721c1c3` | Normal exit 0; independent kernel exit 0; axiom audit passed |
| Widths 0–31 | `job_609659e4a40b4284a430ecf6252524d1` | Normal exit 0; independent kernel exit 0; all 32 audits passed |
| Widths 32–2365 | `job_741de5e38a054ecda28a7828193a06f3` | All 19 normal builds and kernel replays exit 0; all 2,334 audits passed |
| Evidence collection | `job_b23893ceed634a42adc749a0af6ce8c6` | Exact source, object and log hashes, declaration IDs and audit coverage checked |

These are targeted validations of the 21 new modules against the pinned,
previously accepted dependency overlays. No clean whole-branch build is claimed.
`VALIDATION_SUMMARY.json` contains commands, durations, source/object/log hashes
and exit codes. `F031_FOREST_INPUT_VALIDATION.json.gz` additionally contains all
raw normal and independent-kernel logs. Its uncompressed SHA256 is
`57f9a32eca0ddeefb19018c0e40e3d23ad74745d1327bcb39140eb6f7a6d73c6`;
the compressed SHA256 is
`93fb06dec9f379ce968fa3b46a2b43ad4aee2f2a4cc55b0e7e6e1daf0a48165c`.

The validation context retains its inherited overlay's original `base_commit`;
`source_head` and the top-level evidence `base_commit` identify this source
baseline. Exact per-module hashes identify the accepted new bytes.

## Terminal progress and remaining cut

Before this batch, the complete concrete original terminal forest and its
original finite log-input certificates were missing. Now the full candidate
forest is recoverable and independently data-checked, all 2,366 required unique
width equalities are kernel accepted, and one actual final-data box has an
accepted exact enclosure. These are all work on the same F031 certificate;
the 20 width modules are verification batches, not 20 new mathematical tasks.

The precise remaining work is:

1. Bind the complete candidate topology to the existing
   `SourceForest enclose initialSeeds`, preserving all exact/zero leaves.
2. Certify the remaining 2,000,020 final-data leaf enclosures using the accepted
   source nodes and width inputs. Zero/outside leaves may use the existing
   uniform source rule; the count is coverage, not a demand for that many files.
3. Prove the full upper sum is exactly `144590669409566793572719` and apply
   `P2OriginalCompactQ80CompleteSoundnessSourceOnly.forest_integral_enclosure`.
4. Supply that actual compact endpoint to the existing
   `P4AOriginalFourPositiveEndpoints.actual_compact_third_le_original_slot`
   consumer, replace its unaccepted endpoint import, and reuse the existing
   actual four-positive assembly and strict scalar bound with `Tnew` once.

The existing forest theorem does not require replaying priority-heap history or
the two-million-split stopping test. The data generator's stop condition is
preserved to recover the original candidate, but it is not an additional
manuscript proof obligation.

## Reproduction and immutable data

The adjacent exact frozen files are from
`UyNewNas/chen-imbalanced-semiprimes` at
`ba6ec11d800eccc54406490631895e174de85766`:

| Local filename | Upstream path | SHA256 |
| --- | --- | --- |
| `certify_extended_prefix.py` | `verification/data/certify_extended_prefix.py` | `1b77aa5deb90e0f39e06c776847a7e9fff27e23d584036955741b015ca05ad29` |
| `certify_conservative_chen.py` | `verification/data/certify_conservative_chen.py` | `67b9429667e18786058e0fe58676fbe09d556868468f1281166cac2b55f8604e` |
| `frozen_aggregate.json` | `verification/data/certify_extended_prefix.json` | `f13a607d03e46987e12c4192bfe466a20827f1b2778e4659b2210e7aa00c18ab` |

From the repository root, this regenerates the candidate and the already
accepted width source bytes (the producer run takes several minutes):

```sh
python verification/p1a-line-a-20261130/evidence/F031OriginalForestCandidate/export_original_forest.py --out /tmp/f031-original-forest
python verification/p1a-line-a-20261130/evidence/F031OriginalForestCandidate/reconstruct_source_forest.py /tmp/f031-original-forest
python verification/p1a-line-a-20261130/evidence/F031OriginalForestCandidate/generate_width_modules.py --pilot ImbalancedChen/P2OriginalCompactQ80LogWidths0000To0031.lean
```

The last command writes `width_modules/` beside the generator. Those modules
must match the accepted `ImbalancedChen/` sources and `log_width_modules.json`.
The added `--pilot` option was checked by regeneration: all 20 Lean sources and
the manifest are byte-identical to the compiled originals. The input/value JSON
files are immutable exact-integer data, not floating-point calculations.

| Stable data | SHA256 |
| --- | --- |
| Input map, packed `<IQQ` | `4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e` |
| Positive-leaf record to x/y IDs, packed `<QII` | `caa13c7d4e146951c792814da70e578f69385dcc8600e0e1be69dd0c91e19ac4` |
| Width value map | `2f54d5d695fe497aa444245d075b876708232ac1bfc156e8012383667cc78983` |
| Original terminal stream, uncompressed | `3e9793202ff8a1f9837de4c7ae9bc5a08ab3505dc9bb5fcb9a0b3452b911502d` |
| Forest preorder topology | `bf122bfdf9ea6d9116478cfcdc0246084c82fd26e36210617e4795406a3858fd` |
| Aligned lower/upper records, uncompressed | `71a82db6e0cd40c8957d224a4d502f4b76fb0ffda82f66fec3cc1b10eb2c2a64` |

The separately delivered `F031_original_forest_candidate_20261202.zip` contains
the compact topology, aligned bounds, original nodes, receipts and explicit
candidate status. It is 35,615,531 bytes with SHA256
`307fb75fa6238a554913c7561d4e065aca1bbe1e527b4ba8de4d5b49b893f92e`.
It is candidate data for the remaining Lean checks, not an accepted complete
integral certificate. Its compressed bytes and timing fields identify this run;
reproductions should compare exact numeric fields and uncompressed stream
hashes, since gzip timestamps and elapsed times may vary.

`continuation_receipt.json` is the machine-readable boundary for the next
session. Do not redo the accepted 2,366 width equalities or prior Q80 table
blocks; continue from the remaining concrete forest/leaf/aggregation cut.
