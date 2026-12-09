# F031 bulk primitive and accepted-cache audit

Baseline: `7a3c133327281576f7c12bbdbff1cce2abe9314f`, mainline A, S1 `b=3/4`.
Scope: original compact third integral and its actual consumer only. Original
kernel coefficient 4, source region, cap, Q80 scale, both error reserves, manuscript,
S2, B/C and G19 are unchanged. This audit itself ran no compiler or remote job.

## Decision and concrete remaining work

The repeated one-leaf proof/publication design should stop being the default.
There are already accepted actual-function integration suppliers, a finite
original leaf theorem, and a complete original partition. The unpaid work can
be organized as one integration/charge adapter plus finite data batches and
existing block aggregation.

After comparing the paid coarse route and the saved complete-domain screens,
the parent selected **fixed local256**. It requires 2560 direct integration cells,
has a sufficient saved whole-domain conditional budget, and avoids irrelevant
cross-prefix integration error. This is a choice of bounded next work, not a
claim that the full numerical route or final F031 endpoint is accepted.

The new candidate `P2OriginalCompactPrimitive2DLocal256.lean` is source only at
this audit checkpoint. It applies the existing actual `primitive_cell_bounds`,
private `lowerIncrement_sound` / `upperIncrement_sound`, `fastPoint_sound` and
`tailPoint_sound`. It sums directed cell increments before comparing them with
the actual integral. Its integer prefix-difference identity is proved from run
additivity; it never subtracts two lower bounds or two upper bounds for a real
primitive. No point recurrence is re-proved.

The fresh `P2OriginalCompactPrimitive2DLocal256Core.lean` keeps the original
actual core means and log moments. It reuses the accepted private weight,
continuity, floor-mix and root-side helpers, and replaces only the affine
integer query in `oldPiece / oldCharge / coreCharge`. Its
`actual_core_proxy_mean_sound` closes the four moment premises through the
existing historic log backend; `actualCoreCharge_nonneg` supplies the outer
rounding guard. These two new sources and their exact hashes are recorded in
`SOURCE_STATUS.json`. At this source checkpoint, root compiler/kernel
validation is pending. The first interval strict attempt exposed mechanical
typing, spacing and unused-simp issues; those were patched without disabling
the strict linter. No successful compilation is asserted by this audit.

The chosen real outer consumer is **original ref443**, its existing named
`tree_443 / bounds_443 / rows_443`, with accepted `paths_443 / xy_443 / length_443`:

| Property | Value |
| --- | --- |
| Fixed DFS interval | `[260,447)` |
| Original leaves | 187 |
| Relation to prefix18 | Entire block is inside `fixedRows.drop 18` |
| Original integer root | `[82669731840,119978065920,45361397760,64015564800]` |
| Coordinate denominator | `805306368000` |
| Rational xy root | `[657/6400,1907/12800] × [721/12800,407/5120]` |
| Whole-root core/fringe endpoints | `zcore=721/12800`, `zmax=407/5120` |
| Ordering | Entire block is off-diagonal: `407/5120 < 657/6400` |

The parent root rectangle has both core and fringe. This is a meaningful finite
adapter/aggregation test. Existing tree equalities eliminate a new 187-leaf
partition proof. Its numeric charge and all finite leaf conditions still need
their own checked evidence. A theorem with a free numeric bound is not a new
accepted endpoint.

## Material correction to the carried cost reviews

`COST_FRONTIER.md` carried forward the 2026-12-07 reassessment as if all coarse
query adaptation and all 20480 coarse cells remained unpaid. Current baseline
Git also contains **F031Coarse2048Pilot20261207**, a later accepted checkpoint:

- `Coarse2048.query_sound` covers every rational query for the actual primitive.
- `Coarse2048Affine.integral_sound` and
  `Coarse2048Affine.original_reciprocal_inner_query_bounds` instantiate the
  accepted parameterized affine proof on that actual query.
- Coarse cells **0–127**, covering `[2,33/16]`, have a concrete accepted bound.
  Remaining coarse cells for the full route are **20352**, not 20480.
- The pilot reused 1024 old numerical rows through `reader0007 / prefix0007`.
  It did not certify new original point-table nodes or new physical-domain
  coverage, and it did not accept an outer leaf endpoint.
- Four proof objects were archived and restored in an isolated directory;
  Pilot and CoarseAffine were independently replayed after restoration.

The four-module final strict/kernel times were 3.725/8.112, 4.763/7.612,
3.156/5.390 and 2.075/5.244 seconds. Acceptance added 3.204/5.616 seconds.
The acceptance DAG contained 460 project declarations and no project axioms;
the three roots used only the established foundational axioms. These are
historical measurements, not estimates for local256 or the 187-leaf consumer.

## Exact accepted suppliers and identity

`REVIEWED_SOURCE_PINS.json` contains full source paths, byte lengths, SHA256 and
available Git blob identities for all sources read here. The important types
are:

```lean
-- Existing actual-function analytic rules.
primitive_cell_bounds {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
  (b-a)*(fbar a+fbar b)/2 ≤ (∫ t in a..b, fbar t) ∧
  (∫ t in a..b, fbar t) ≤ (b-a)*fbar ((a+b)/2)

P2OriginalCompactPrimitive2DQuery.fastPoint_sound (q : ℚ) :
  q80 (fastPoint q).lo ≤ fbar (q : ℝ) ∧
  fbar (q : ℝ) ≤ q80 (fastPoint q).hi

P2OriginalCompactPrimitive2DQuery.tailPoint_sound {s : ℝ} (hs : 12 ≤ s) :
  q80 tailPoint.lo ≤ fbar s ∧ fbar s ≤ q80 tailPoint.hi

-- Existing full original leaf semantics.
P2OriginalCompactPrimitive2DLeaf.box_sound (R : Rect) (ps : List ZPiece)
  (hg : leafGuard R)
  (hc : zmax R > 1/100 → chain R (1/100) (zmax R) ps) :
  (∫ t in leafRegion R, compactKernel t) ≤ q80 (boxCharge R ps)
```

Here `fbar` is the actual `actualExtendedThirdLowerFactor`, including its zero
extension below two. The original leaf is the actual compact-region intersection
with the xy rectangle. Its guard retains ordering, cutoff and logarithm guards;
its z-chain retains exact adjacency, endpoint coverage, cap witnesses, and the
core/fringe split.

The fixed original query and leaf objects are already among the current 96
project imports. In particular:

| Module suffix | Current object SHA256 |
| --- | --- |
| `Primitive2DSoundness` | `4f0926a1602b3be4daa9a3f97fd66e7077b096ae93a9d66ba86d2eb9fdfa8587` |
| `Primitive2DTableBridge` | `d73d5f73d5d3f4331a6340f731b32a72b760796c0b0488f016bc690438e70a57` |
| `Primitive2DFast` | `75c1eec807be510a5671d42693252cde458b4f43f5221ddb7db0490f9bf8a340` |
| `Primitive2DQuery` | `1da2bef506deccff9098ada6f142d26e92d2e82341d66d8dbd5c40058730224f` |
| `Primitive2DQueryTail` | `0c438633416ec0c67542f8fe29d0cee7cd5a41deed283d75ff4c036ba3f36a11` |
| `Primitive2DLeaf` | `a82bbbc8aab9f7eda96d61d459e72f28828f02e2cb81be983387b842f37e491e` |

The prefix18 recorded imports total 96 objects / 90938608 bytes, with 94 old
pins matched. They do not include Coarse2048, CheckedRows, the complete
CertifiedReader or the old forest upper checker. Absence from this import list
is not absence of their historical mathematical acceptance.

## Coarse-cache locations and compatibility boundary

The historical workroot is `/workspace/f031-coarse2048-20261207.ltshg3ue`;
the verified delta restore is
`/workspace/f031-coarse2048-restore-20261207.u74ltjvx`.
Objects are in `lib/ImbalancedChen/`. The parent reported a bounded current
read-only probe finding all four exact objects at both paths:

| Module suffix | Bytes | Object SHA256 |
| --- | ---: | --- |
| `Primitive2DCoarse2048` | 592168 | `0f56e74c36e7b3f4beef3abed3f12975fa958e001c72112f74b71a92174df1a4` |
| `Primitive2DCoarse2048Pilot` | 342240 | `efdf8445cee2dab254a16b26b4178ed0df831ce42ba686c1523115d6a2738991` |
| parameterized `Primitive2DAffineCandidate` | 399080 | `467f6b099f0ec880863d9550c51f0e69c5e573ceba77ec7393a5c29527ceb670` |
| `Primitive2DCoarse2048Affine` | 26576 | `c528a471120883bf2a9c27214a949b348de7c1ca88911edaf688b1dd8aa77524` |

The 529875-byte `OBJECTS.tar.gz`, SHA256
`6755c0f9a381c9c2384e2a1c930e1141babdd2af5fed56e61e445ceeb2eb48a5`,
is in the baseline Git evidence. Its dependency root is
`/workspace/f031-leaf-numeric-20261207/lib`. The recorded common query objects
match current prefix18 pins. The parent also found `Block0007.olean` at that
root with SHA256
`0d619a7df3e1cfbb2f289676ec02a4d3eafd0a97329b78f4140e9ffbd34650d3`.

The parameterized affine object differs from the current original affine
object (`608b2958f290174f2fb7abc49631af1a14b8f575282e92eb9d49a4cbda09da97`).
The newer proof preserves the old public API and adds `integralWith_sound` and
`original_reciprocal_inner_query_boundsWith`, but automatic compatibility with
all old objects must not be assumed. The source import graph has 39 modules
at or downstream of that import; this is a possible compatibility surface,
not a required rebuild count. The actual accepted prefix18 final DAG has
**zero reachable AffineCandidate declarations**. Source imports and actual
proof dependence are different measures.

The selected Local256Affine module uses a fresh namespace and the direct
interval supplier, retaining the current original affine object. This avoids
requiring a global replacement of the accepted 96-object environment.

## Full reader and old high-coverage certificates

The old complete point table is mathematically paid: 163840 dynamic nodes in
640 blocks, plus 32769 constant-prefix nodes. Existing identities are:

- `P2OriginalCompactQ80EncloserSourceOnly.sourceState_eq_historical`;
- `P2OriginalCompactQ80EncloserSourceOnly.sourceTable_eq_historical`;
- `P2OriginalCompactQ80CertifiedReader.certifiedReader_eq`;
- `P2OriginalCompactPrimitive2DFast.tableArray_lookup`.

CertifiedReader source SHA256 is
`8432581083433acf74c719f2799c09a6738a4f7cd93e462cecd1948ccbeb289c`;
its accepted object SHA256 is
`c5a3c5d8aedd4ab8bc7159caf402dc46302e54a0f9659f1a5db8bef7d9a19f0d`.
The parent found no object at the exact historical
`/workspace/p1a-f031-forest-upper-20261202/lib/ImbalancedChen/P2OriginalCompactQ80CertifiedReader.olean`
path. Its P1 compiler/system probes returned unavailable/429 and were not
retried.

The exact published ForestUpper manifest and Q80NumericBlocks Git tree contain
source and receipts, not a restorable full object closure. The separate
`75f0f836e472cc1dbd97d22ab6907365529bb8a4` publication contains the last
388200-byte NodeBlocks0624To0639 object, SHA256
`7e406cfae0f888e8c5de6e27c99b3f9b34a9f636f044a15ff112563b12fb0e9a`.
The recorded 34 MiB, 234-module dependency pack is explicitly not uploaded or
restored in the receiver. **No known published restorable full reader closure
was found in these exact entries.** This does not assert global absence on
other hosts or in uninspected archives. Recovery/migration or necessary rebuild
is an actual unpaid engineering cost, not new point-table mathematics.

The old 3D forest already has a genuine list checker:

```lean
P2OriginalCompactQ80LeafUpperCertificate.checked_batch reader width
  hreader hwidth rows hcheck :
  ∀ row ∈ rows, (enclose row.1).upper ≤ row.2
```

It preserves the original integer interpreter and consumes globally proved
reader/width equalities. `ForestUpperAssembly.leaf_upper`, `split_upper` and
`cons_upper` already compose its concrete witnesses; full
`forest_integral_enclosure` bounds the actual original compact correction.
No replacement 3D checker is needed. Its accepted coverage is 768 of 2000021
original 3D leaves: 765 leaves in fourteen complete roots and a separate
three-leaf subtree. The remaining 1999253 leaves belong to a different
partition from the current 2D 11290 remainder. These counts cannot be added,
subtracted or identified. Transferring a partial old integral bound to ref443
would still require an exact same-kernel region containment/partition bridge;
subtracting two upper bounds would not establish a remainder bound.

## Exact whole and mixed budgets

`SAVED_WHOLE_BUDGET.json` performs only rational arithmetic on pinned saved
whole-domain screens and the current prefix18 budget. It does not run a table,
screen or Lean certificate. The current conditional compact cap is

```text
17633324685572149531600600710598341651829481219 /
147591355096220122794678061909935321513984000000
```

It is approximately `0.11947396698184896`. It retains the current exact
other-cost ledger. The slightly smaller historical grid-screen cap used the
then-recorded rounded paper endpoints; no unrecorded budget change is made.

| Method | Saved complete numerator / 2^80 | Current conditional whole margin | New integration cells still unpaid before this turn |
| --- | ---: | ---: | ---: |
| original fine16384 | 144430206716811048148956 | 4.1001186767942225e-6 | 154624 |
| cross2048 | 144434176066502328162186 | 8.167495677240498e-7 | 20352 |
| local512 | 144428840790489194162871 | 5.2299864484077065e-6 | 5120 |
| local256 | 144431648839565123396599 | 2.9072226937016e-6 | 2560 |

The original fine prefix18 charge was directly re-summed from the frozen 18
rows: `1637284467372814195`. The accepted bound is
`2725804391339037374`; its premium is `1088519923966223179 / 2^80`, about
`9.004025774825556e-7`.

For a method with whole charge W and its own first-18 charge C18, the mixed
candidate is `W - C18 + 2725804391339037374`. **Cross2048 mixed passes precisely
when C18 is at least `1738414750758346393`** under the current strict cap.
The saved reassessment contains whole totals, not these per-leaf coarse/local
charges. Substituting the old fine C18 gives a negative diagnostic margin of
`-8.36530097585058e-8`, but does not prove the actual coarse mixed candidate
fails. The parent subsequently authorized a single shared Python table for
the bounded 18-row and ref443 numerical screen; its results belong to that
separate screen evidence.

Local512 and local256 have enough saved margin even under the conservative
payment W plus the entire accepted prefix18 bound: residual conditional
margins are respectively `2.975253902280149e-6` and
`6.524901475740421e-7`. This uses nonnegativity of the producer's charges and
is a sufficient screen, not the exact mixed value. A new complete integral
certificate may use its own better whole bound while preserving every old
prefix18 proof. It need not force the old loose bound into its arithmetic.

All these comparisons remain conditional on the actual remaining gains and
same-policy budget inputs. They do not close those inputs or F031/F037.

## Why data batches alone were insufficient

Existing `Leaf.box_sound` is tied to the original fine-query charge. Its
`Paired.piece / pairedUpper`, `Fringe.rawCharge / fringeCharge`,
`Core.oldPiece / oldCharge / coreCharge`, and the log-moment charge assembly
call the original affine integer function. Accepted coarse or local inner
soundness does not silently change their numerical definition.

The shortest necessary adaptation retains these actual mathematical suppliers:

1. Direct local256 interval soundness, then the actual affine/reciprocal
   inner integral, including zero and both slope signs.
2. Feed those local lower/upper affine integers through the existing paired
   increment, new mean and old chord arguments. Only the integer query layer
   changes; actual `core_new_mean`, `core_old_raw_mean`,
   `core_old_chord_mean`, and `Fringe.proxy_arguments` are already paid.
3. Reuse `Outer.proxyKernel_integral_eq`, `actual_kernel_le_proxy` and
   `outer_rounding_sound` for the actual coefficient 4. The chosen ref443 is
   entirely off-diagonal, so a new diagonal adapter is unnecessary for this
   bounded test.
4. Use the original rational z-chain and existing actual slab split identities,
   then the accepted ref443 tree/list integral equality. Certify a finite list
   of data, rather than one fresh prefixN module and recovery package per leaf.

This is a real adapter obligation, not a free numeric assumption. New local
cell data, log/charge evaluations, cap/chain finite checks, the final original
block charge and compatible actual consumer acceptance must still be paid.
The exact unique query-anchor count for ref443 is not inferred from 2560,
11308 or 91193; it must come from that block's concrete query trace.

## Finite acceptance and stopping test

The bounded next validation is one coherent chain:

- Validate the Local256 interval proof and its actual affine consumer in the
  existing pinned environment.
- Use `Block0007 / PrefixOK 33792` to evaluate **16 local256 cells** on
  `[2,33/16]`, reading 1024 previously accepted fine rows. This tests the new
  accumulation without point recurrence replay or full reader restoration.
- Connect the fixed 187-leaf original ref443 consumer. A symbolic adapter may
  remove an analytic premise even while concrete arithmetic remains blocked;
  report it as such, with numerical coverage still zero.
- Admit further data batches only after the actual block charge, complete
  original-domain consumer, strict/kernel/DAG/axiom evidence and cache
  identities are accepted, with measured remaining data costs. Do not schedule
  all 2560 cells merely because the 16-cell pilot passed.

If the next concrete block evaluation still requires the unavailable full
reader closure, stop at that precise cache/data obligation. Do not repeat
the old blocked coarse pilot, widen to a cache hunt, or silently rebuild old
point certificates. If local interval correctness or the real block adapter
cannot be validated, keep its source status and diagnose that exact failed
premise before scaling. No extra point, geometry, gain or external theorem
project is authorized by this method audit.

## Coverage and root accounting

This audit adds no accepted finite numerical coverage. The incoming original
2D accepted IDs remain 18, with 11290 actual remainder terms. A future complete
11308-row certificate could newly cover at most those 11290 IDs; old 18 IDs
must not be counted twice. New local-grid integration cells are a separate
metric from physical leaf coverage. Original F / S1 root closures remain
**0 / 0** and F031 / F037 remain **OPEN / OPEN**.
