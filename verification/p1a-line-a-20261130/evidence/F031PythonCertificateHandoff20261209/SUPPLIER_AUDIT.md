# F031 many-integral consumer audit

Baseline: `7a3c133327281576f7c12bbdbff1cce2abe9314f`, accepted prefix18.
The initial audit is read-only. Subsequent source files were explicitly requested
by the parent agent; all new files remain in this directory. No compiler,
remote queue, repository edit, commit or publication was performed here.

## Main finding

A complete original cut-tree subtree can already be grouped into one actual
integral by composing existing accepted declarations. This needs no new
partition theorem, generic tree framework or replay of the 11,308-leaf tree.
The previously accepted `P4AOriginalCompactPrefix9Split` is an exact example:
its three original DFS leaves become one actual parent-region integral before
the numeric bound is applied.

The smallest reusable analytic statement is
`OriginalThirdCompactPartitionSourceOnly.integral_eq_sum_closedLeaves`:

```lean
(tree : ClosedCutTree) {s : Set Point}
(hs : MeasurableSet s) (hsub : s ⊆ compactRegion) :
(∫ t in s, compactKernel t) =
  ((closedLeaves tree s).map (fun c => ∫ t in c, compactKernel t)).sum
```

`P4AOriginalCompactIntegerPartition.closedLeaves_eq_map_pathBounds` identifies
those same regions with the integer path list:

```lean
(tree : ClosedCutTree) :
∀ b : Bounds, xyCuts tree = true →
  closedLeaves tree (regionBounds b) = (pathBounds tree b).map regionBounds
```

The remaining interpretation is the already accepted
`regionBounds_eq_leafRegion_toRect (b : Bounds)`.
Every region still intersects `compactRegion`; `toRect` only encodes XY and
its placeholder z fields make no numerical assertion.

The shared coordinate faces are paid by
`coordinate_face_volume_zero` and `compact_integral_closed_split` inside the
existing integral theorem. Closed child regions are not asserted to be
literally disjoint. There is no new geometric inclusion or non-overlap
obligation for an unchanged named subtree.

Exact source declarations and their source hashes are in
`DECLARATION_EXTRACTS.txt` and `SOURCE_EXTRACT_INDEX.json`.

## Named blocks and the 187-leaf candidate

The accepted concrete partition has 61 base chunks of at most 256 leaves and
60 composition nodes. Each has named `tree_n`, `bounds_n`, `rows_n`, `xy_n`,
`paths_n`, and `length_n` declarations. `NAMED_BLOCK_INDEX.json` records their
DFS intervals and independently replayed raw/normalized path bounds.

The full frozen tree SHA256 is
`4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31`.
All 11,308 source IDs replay in the accepted order. The first 18 are exactly
`[0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54,15]`; drop18 has 11,290 terms.

| Original node | DFS interval | Leaves | Consumer observation |
|---|---|---:|---|
| 229 | [0,231) | 231 | Overlaps accepted prefix18; cannot replace its whole integral while retaining the existing prefix bound exactly. |
| 257 | [231,260) | 29 | Complete named untouched subtree. |
| 443 | [260,447) | 187 | First named 64–256-leaf chunk wholly beyond prefix18; nominated for the many-ID method pilot. |
| 540 | [447,545) | 98 | Complete named untouched subtree. |
| 698 | [545,704) | 159 | Complete named untouched subtree. |

For ref443 the accepted literal is

```lean
bounds_443 = ⟨82669731840,119978065920,45361397760,64015564800⟩
```

with denominator `805306368000`. Its XY rectangle is
`[657/6400,1907/12800] × [721/12800,407/5120]`.
Raw and normalized bounds agree at this node. The parent z values satisfy
`zcore = 721/12800 < zmax = 407/5120`, so both core and fringe portions exist.
Also `407/5120 < 657/6400`; every descendant is off diagonal. A pilot using
this block needs coefficient 4, with no diagonal-halving adapter.

All 187 literal entries in `rows_443` were compared to the frozen original
tree path replay, independently of the list header/count metadata.

## Concrete consumer source and remaining numerical obligation

`P4AOriginalCompactBlock443Consumer.lean` is a concrete consumer source, not a
new numeric certificate. It imports only accepted prefix18, and uses the
existing ref443 tree, path and axis proofs. Its identity obligations are:

```lean
(fixedRows.drop 260).take 187 = rows_443
fixedRows.drop 18 = beforeRows ++ rows_443 ++ afterRows
```

Here `beforeRows = (fixedRows.drop 18).take 242` and
`afterRows = fixedRows.drop 447`. They have 242 and 10,861 actual integrals.
The source obtains the complete original-integral equality from the already
accepted prefix18 equality and the ref443 integral equality. Its conditional
numeric endpoint has precisely one new premise:

```lean
(N : ℤ)
(hblock : (∫ t in leafRegion (toRect bounds_443), compactKernel t) ≤ q80 N)
```

Its conclusion is the previous prefix numerator plus `N`, followed by the
11,103 retained actual integrals. This is a noncontiguous covered set of 205
source leaves if the numerical premise is later discharged. The accepted
contiguous prefix remains 18; it must not be reported as prefix205.

The source-only audit JSON records local identity checks. The parent later
reported a copied consumer with documentation/#print changes passed strict
compilation (18.192 s) and independent kernel replay (13.859 s), object size
120,760 bytes. That parent result accepts the conditional consumer and exact
187-term aggregation; the concrete numerical premise remains open. Its raw
receipt belongs to the parent-controlled compiler workroot.

## Existing finite checkers: what they do and do not supply

The paid `P2OriginalCompactPrimitive2DLeaf` interface already supplies:

```lean
box_sound (R : Rect) (ps : List ZPiece)
  (hg : leafGuard R)
  (hc : zmax R > 1/100 → chain R (1/100) (zmax R) ps) :
  (∫ t in leafRegion R, compactKernel t) ≤ q80 (boxCharge R ps)
```

`leafGuard` and `chain` have decidable finite data checks; `chain` requires
exact start/end coverage, original cap witnesses and the original split
conditions. `chain_integral_sound` sums all z pieces, and `box_sound` applies
the outer ceil once. These are genuine actual-integral suppliers.

They do not turn archived trial2 integer charges into accepted endpoint
equalities: the charge computation must still be certified. Their integer
operations currently call the original primitive query. Replacing a query
method requires a separate specifically proved numeric operation and
physical consumer; one cannot relabel `boxCharge` as a Local256 result.

Two other existing checkers were inspected:

* `P2OriginalCompactPrimitive2DCheckedRows.BlockOK`, `extendRows_sound`, and
  `primitive_block_sound` check the original point-table recurrence and
  primitive prefixes. They do not aggregate actual outer XY leaves. This
  accepted historical module is absent from the current 96 imports.
* `P2OriginalCompactQ80LeafUpperCertificate.upperBatchCheck` and
  `checked_batch` verify the older RawBox enclosure interpreter. They are
  not the Primitive2D Rect/chain interface and are absent from the current
  96 imports. The check proves an integer enclosure comparison, with the
  actual-integral theorem and source geometry still needed separately.

The standard finite list sum machinery and the already accepted tree
integral theorem are sufficient for a selected block. No additional
generic list/checker framework is justified by this consumer audit.

## Local256 adapter boundary selected by the parent

The parent selected the bounded Local256 method after the initial coarse
query audit. The new affine source is
`P2OriginalCompactPrimitive2DLocal256Affine.lean`; its numerical input is
the exact Local256 API:

```lean
interval_sound (s t : ℚ) (hst : s ≤ t) :
  q80 (interval s t).1 ≤ (∫ u in (s:ℝ)..(t:ℝ), fbar u) ∧
    (∫ u in (s:ℝ)..(t:ℝ), fbar u) ≤ q80 (interval s t).2
```

For a nonzero slope it sorts `A*l+C` and `A*h+C`, divides the local interval
pair by `|A|`, rounds outwards, and clamps to nonnegative values. It reuses
`compact_inner_affine_primitive` and `primitive_add_cell` only as identities
of actual integrals; it does not subtract two numeric primitive prefixes.
For a zero slope it directly reuses the accepted original affine API's
constant-point branch. The reciprocal inner theorem reuses the existing
`compact_inner_reciprocal_substitution`.

The current `AffineCandidate` object is retained unchanged. Its private
floor, ceil and clamp proofs are referenced through the already available
OpenPrivate tooling. This avoids a silent replacement by the later
parameterized coarse-query version of the same module name.

The minimal raw Local256 physical adapter is specified in
`RAW_LOCAL256_ADAPTER_PLAN.md`. It preserves the negative old affine
contribution, the exact original cap check and the physical compact region.
Selection of raw-only versus paired bounds is a numerical budget decision,
not a geometry issue. The parent owns the subsequent z-chain/outer-total
adapter; that adapter is not duplicated here.

## Compiled object pins and scope

The current accepted `IMPORT_IDENTITY.json` SHA256 is
`7547f90c293d6c2c63877f641a23848d86292c39fa9d3a81a4c18d75302ecef8`.
It records 96 project imports, 90,938,608 bytes, all 94 inherited pins
matched and no mismatch. `SUPPLIER_PINS.json` preserves every module/hash
and highlights the relevant partition, leaf and prefix suppliers.
The accepted delta restore manifest is
`682b97415804d29dc879af32d60494a8e4e5651e7e3475b5502ba560d7a6614e`.
This audit reads those receipts; it does not claim a fresh remote check of
all 96 binaries or a standalone environment archive.

`Part4ActualThirdFiniteDensityReserve` is an analytic approximation/tail
consumer, not a finite numerical leaf checker. Its `Tnew`, density `u/4`
charge, remaining reserve and separate compiler reserve are unchanged.
Every proposed block theorem uses the same compact kernel (including its
factor 4, actual negative-delay lower factor and original gates). The
unpaid F031 whole compact bound and downstream F037 remain open.
