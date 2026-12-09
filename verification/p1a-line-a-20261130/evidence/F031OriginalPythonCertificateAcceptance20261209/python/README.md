# F031 ORIGINAL certificate export for S1

**Status: `PYTHON_CERT_VERIFIED` with the matching frozen full numerical replay reused. No new Lean numerical proof is claimed.**

This export follows `python-numerical-certificate-policy.md` from skill version 0.1.10 and the published `F031PythonCertificateHandoff20261209/NEXT_ACTION.md`. Scope is mainline A / F031, original fine-grid numerical semantics, the accepted prefix18, and exactly the remaining original `fixedRows.drop 18`. The baseline is `d0d4ac8af1244716b078fac1776f8f7dc5c00cba`.

## What was reused and what ran now

The original `trial2.json` supplies all 11308 final XY rows, Q80 upper charges, and per-leaf piece counts. Its accompanying pinned `validate_2d.py` and `REPLAY.json` record the complete exact replay of all 11308 charges, the 91193 inner pieces, the original point-table stream identity, and full partition/cap checks. The numerical replay is **reused, not rerun in this export**. Its original process exit code is not separately archived in `REPLAY.json`; this report does not invent one.

The initially absent-looking cap and z fields are already present in the published `F031CapGeometry20261207` archive. Its original `CAP_WITNESSES.json.gz` contains every precise rectangle, plane, witness, core flag, and original piece/subpiece index. All six archive parts and the reconstructed archive/payload hashes were checked. No new planes, witnesses, partition, or grid were generated.

This run checked the pinned sources, traversed the accepted original binary cut tree, matched every normalized leaf to the immutable trial2 row, and matched the complete DFS order to the pinned `SOURCE_MAP.json`. For the consumed 11290 rows it checked exact original cap predicates, all z-chain endpoints and adjacency, core-boundary guards, the diagonal-above symmetry guard, and the original logarithmic guards. It summed the archived integer charges and checked the current strict F031 scalar inequality. The original finite cap predicates and logarithmic algorithm were reused from their pinned Python sources.

Observed command:

```bash
python3 /workspace/scratch/26b31f583672/a-repo/verification/p1a-line-a-20261130/evidence/F031OriginalPythonCertificateAcceptance20261209/python/export_original_certificate.py --output /workspace/scratch/26b31f583672/a-repo/verification/p1a-line-a-20261130/evidence/F031OriginalPythonCertificateAcceptance20261209/python
```

The delivered script ran from this repository evidence directory using automatic Git-root discovery and the explicit `--output` shown above. It exited **0**, with measured elapsed time **9.344582 seconds**. This run constructed **0** point tables, **0** primitive tables, and evaluated **0** box charges. The necessary finite export passed, and both compressed certificate payloads plus the exact-budget and input-pin files were byte-identical to the preceding accepted export. `EXPORT_RECEIPT.json`, `EXPORT_STDOUT.log`, and the empty `EXPORT_STDERR.log` record that boundary.

## Data shape and exact source scope

| Export | Original DFS range | Leaves | Original z subpieces | Original Q80 upper sum |
| --- | --- | ---: | ---: | ---: |
| `REMAINING11290.json.gz` | `[18,11308)` | 11290 | 91161 | 144428569432343675334761 |
| `BLOCK443_187.json.gz` | `[260,447)` | 187 | 1162 | 633014006619969263394 |

The full remainder contains 11146 off-diagonal leaves and 144 diagonal leaves; its subpieces comprise 79307 core and 11854 fringe pieces. The ref443 subset is entirely off-diagonal, with 859 core and 303 fringe pieces. The actual physical kernel coefficient remains **4**. The producer's diagonal symmetry uses the original outer multiplier **2**, while off-diagonal leaves use **4**.

Each row contains the immutable original ID, global DFS index, remainder index, original trial row, integer XY coordinates and denominator, raw and normalized tree-path bounds, path references, original Q80 charge, log-width integer endpoints, and all original zpieces. A piece preserves the original cap-row index, producer piece/subpiece indices, z start/stop, rational plane, witness and core flag.

The `lean_rect` field is **exactly** `[X0/DEN, X1/DEN, Y0/DEN, Y1/DEN, 0, 0]`, with `DEN = 805306368000`. Those final zeros match `P4AOriginalCompactIntegerPartition.toRect`; they are placeholders. The genuine z cutoff and endpoints are separately preserved in `z_cutoff`, `zmax`, `zcore` and every original piece. No physical endpoint was replaced by a zero placeholder.

The manifest excludes the already accepted IDs

```text
[0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54,15]
```

and verifies exact unique remaining coverage. Ref443 is the same complete original tree block and is an exact sublist of the full remaining certificate, rather than a second independently counted batch.

## Exact budget and the two different targets

All Q80 numerators below have denominator `1208925819614629174706176 = 2^80`.

| Quantity | Numerator |
| --- | ---: |
| Frozen original 11308-row sum | 144430206716811048148956 |
| Frozen original first18 row sum | 1637284467372814195 |
| Original remaining11290 sum | 144428569432343675334761 |
| Already accepted prefix18 bound | 2725804391339037374 |
| Accepted prefix18 plus original remainder | 144431295236735014372135 |

The accepted prefix18 is 1088519923966223179 Q80 units larger than the original first18 trial charges. Removing those 18 **data charges** from the whole data sum and adding the accepted prefix18 gives the mixed bound. This calculation does not subtract upper bounds on real integrals; the Lean consumer uses the exact partition identity and the existing accepted prefix theorem.

The frozen original trial passes the producer's internal stopping target `11947/100000`. **The mixed bound does not pass that old stopping target.** It exceeds that target by exactly

```text
2898648047708968712979 / 3777893186295716170956800000.
```

The actual current F031 compact endpoint is `11960259849166/100000000000000`. The mixed bound is strictly below it, with exact gap

```text
972742754116590582569069099649 / 7378697629483820646400000000000000 > 0.
```

The corresponding integer cross-product difference is

```text
11960259849166 * 2^80
  - 144431295236735014372135 * 100000000000000
  = 15937417283446220104811628128649216 > 0.
```

`EXACT_BUDGET.json` therefore records three separate facts: historical original trial target passed; mixed old producer target failed; mixed frozen F031 compact endpoint passed. No gain endpoint, same-policy requirement, independent error allowance, or F037 obligation is discharged by this compact-only export.

## Declared consumer interface

The written consumer is `P4AOriginalCompactCertificateConsumer.originalCompactThird_le_original_certificate`. It reuses original `P2OriginalCompactPrimitive2DLeaf.box_sound` and original partition/prefix18 identities. Its four exact finite premises remain explicit:

1. `hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect`. This is equality of the complete canonical six-field `Rect` values, including `z0=z1=0`, in original DFS order; it is not merely agreement of free XY fields.
2. `hGeometry : ∀ row ∈ rows, GeometryOK row`. Each original `leafGuard` holds and the original `chain` covers every nonempty z range, including cap/witness and symmetry checks.
3. `hNumeric : ∀ row ∈ rows, NumericOK row`. Each **original** `boxCharge` on those exact pieces is at most that row's archived Q80 upper. No Local256 charge is used.
4. `hSum : (rows.map Row.upper).sum = originalRemainderUpper`, where `originalRemainderUpper = 144428569432343675334761`. This is the exact integer equality used by the root consumer.

`concrete_lean_rows_instantiated = false`. **All four concrete premises remain undischarged in Lean.** The ref443 file is an exact data subset for reference and reuse; its 187 rows do not satisfy the full11290 consumer's source-list or sum contract by themselves.

This is the S1 external-numerical-certificate boundary. Python checks and archived values do not construct these Lean proofs. A subsequently compiled conditional consumer should be reported as `LEAN_CONDITIONAL_NUMERIC`, with actual compile/kernel/dependency status separately recorded. The present export itself ran no Lean.

**New Lean numerical coverage is 0; unconditional actual remaining coverage stays 11290. Newly closed frozen formulas are 0. F031/F037 remain OPEN.**

## Files and identity

`MANIFEST.json` contains the full immutable remaining ID list, subset IDs, source roles, counts, budgets, output hashes and current-versus-historical verification scope. `INPUT_PINS.json` binds every source and archive part. The exact frozen source inputs needed for inspection are retained under `inputs/`.

| Artifact | SHA-256 |
| --- | --- |
| `export_original_certificate.py` | `90c8d952212fd51328ffced689eb2ea0bf8d084831f6cf84c711e1fba98af23c` |
| `REMAINING11290.json.gz` | `22e5558e9975516baff8c5221c0372755137e81be7500ee6a9e3233fb7a2e115` |
| `BLOCK443_187.json.gz` | `d9d8394831eff549f91d0ec8612f922eccbd6b1b14890c594898fd7d87e7b2de` |
| `MANIFEST.json` | `711b0b46a38331190378ddb93a8823cdd85530b0ba7b3316fb6fa7824b252640` |
| `EXACT_BUDGET.json` | `e5e59496e21a23ed4eefa01783f6c5c3a74302ea5b34ba7e9875efccf41c5afc` |
| `INPUT_PINS.json` | `aa3fb60372868be3cee2b0afa2f7b3fc5020ae439355eb21ef053c80a709cbc9` |
| `EXPORT_RECEIPT.json` | `941e3898223fdb9832f03595e147f195e28f0be7ddb632fd1f85871838562051` |

The exporter accepts optional `--repo PATH`; when omitted, it discovers the repository with `git -C <script-directory> rev-parse --show-toplevel`. Output defaults to the script directory and can be selected with `--output PATH`. It requires the same pinned Git objects and frozen baseline, and reuses the archived numerical replay without constructing a full table. The command above exercised automatic repository discovery at the actual delivered location. Timing and invocation metadata may change; deterministic certificate payloads remain unchanged.

The immediately preceding script, 9.106041-second receipt, stdout/stderr and README are preserved in `history/` without duplicating the certificate data. `history/PRIOR_EXPORT_RUNS.json` also retains the observed initial 8.269796-second run metadata and explicitly distinguishes it from the saved later source/receipt revision.
