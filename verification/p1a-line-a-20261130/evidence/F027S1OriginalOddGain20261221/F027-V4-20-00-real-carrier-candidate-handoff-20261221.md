# F027.bind / 20:00: real V4 half-open carrier candidate

**SOURCE_ONLY, not elaborated.** Prepared `F027-V4-20-00-ActualFifthCarrier.lean`, 19,632 UTF-8 bytes, source SHA-256 `5425070e982791666abf174b2a645ba3de66cb22a14e5b145802e00d8a6c8eb5`, 421 lines. I verified exact notes roundtrip, delimiter balance, and absence of sorry/admit/native_decide/unsafe/new axiom. Optional gzip transport with mtime=0 is 5,695 bytes, base64 7,596. No new Lean run, compiler submission, enumeration, numerical replay, public writes, or user environment/quotas.

## Exact input and what this source actually does

- True front source at GitHub `195738db834dfd28a2ae1406b061de8cab1075e8`, `verification/p1a-line-a-20261130/evidence/F037S1FrozenCut20261221/F037-X37c-V4-exact-front-reference-20261221.py` blob `a33d37c3839bd33f4e778facfa6119397bc06b4a`; true original G1/G2/G3 selector in same snapshot `F037-V4-original-rank5-archive-selector-20261221.py` blob `1ad08da49052b08137013e98af407671a53da867`; original run log blob `dbf177c94d241de15399209b2ce873e056d14b4b`. Carrier/primitive audit published `42862ef2775c9865278456fb0befa9aed1df3186`. No historical heldData equality assumed.
- `actualThirdCap` is the physical cap projection of the concrete front: `firstKey` gives μ to the left, firstStop is x<ρ−256h, high half selects G5/G6 only on those same whole-box conditions, low half reads the exact two small branches or six right-corner candidates. There is no abstract supplied keep predicate. Only the numeric cap (not auxiliary license/ tie tag) enters the literal rank-1/3 query. `v4Parent` keeps every even selection; >4 not used by splice. `v4Parent_first_four_iff` unfolds reversed list and actual FirstExitValidSelection, not a policy-equality hypothesis.
- `frontier_iff_prime_box_in_true_cell` obtains the full iff using exact old-gate-free `mem_actualPrimeFrontierTuples_iff_of_cutoff_le_cap`, `mem_actualPrimeBoxTuples_log_iff`, and positivity of log N for order. It does not accept a carrier equality in its arguments. The only cell inputs are D>0, h≤a, both actual-coordinate endpoint containments, first-box x<μ, and the same actual cap≥N^ρ. The source geometries imply these: take a=1/800 with h≤2^−48; closed lower endpoints ≥1/50, first upper≤39/200<μ, all others similarly bounded by ρ, and D divisible by the 400, 800, 204800, cutoff and existing common mesh denominators. `trueCarrierRegion_eq_affine` supplies the actual six strictly tested nonzero affine forms, without either fifth own cube. `originalCell_eq_logPrimeMeshCell` matches the same grid to the positive-cut cell supplier at 19:30 using integer offset D*a and m+1=D(ρ−a). These are exact arithmetic/source projections, not new number-theoretic assumptions.
- `AlignedRow`, `alignedOwnerIds`, `aligned_mem_owner_iff_on_cell` give exact original positional half-open lookup from raw row bounds lifted to the same integer denominator D. They deliberately never deduplicate positional rows. `selectedConstant` is exactly min(A(sum_I lower),C(sum_I upper))−2e. `lookupThenStep` distinguishes no-hit/unique-hit/conflict, and `actualConstantStep` retains the old value at ties; a strict candidate failing original full/complement upper-corner guards produces failure, not a silent alternate policy. `actualBothFifthCaps` forms the two fifth choices using a *single* actual G1-or-inherited fourth cap on the four-coordinate projection. It is a compact fifth-source reader on cells satisfying the earlier geometry, not a claim that every grid cell is compact or that a global V4 owner database is typed. The expected data input is the real `originalRows4/originalAdmission4`, older `ArchiveIndex/archiveRow` and tagged new `Position/rawRow`, converted by exact common denominator; this is not yet instantiated in an accepted Lean object. Guard, positional uniqueness and endpoint evidence is reused from the unchanged Python certificate, not attached as Lean axioms or re-evaluated.

## Imports and first admissible command

Compared exact frozen GitHub source bytes to historical x86 checkpoint at run 42753193835; object entries are COMPILED_CHECKPOINT_ONLY_NOT_KERNEL_ACCEPTANCE. No required binary appears in the currently available subset, and no Darwin ABI acceptance was demonstrated. Direct project imports and recorded .olean hashes:

| Module | Git blob | Historical .olean SHA-256 |
|---|---|---|
| FirstExitFrontierTupleReindex | 58c764bf739aea3e971c765af43ba6490a1a8c8d | d145b8baa4e2e095cdd9989c1f58019488f51c96b05fcc94ea910594abcb16c5 |
| FinitePrimeGeometryCore | fe7756f82e10c5ddf2f163535d35f0cb17d688dd | 0cb79ff0e04728c8f9bf78123134d01c381b2be2aeb0bc93e07c325a127f122c |
| AffinePrimeGates | b8ea72fe304d766673ad2df36a1d1091c41a4c4f | 61130a6360dc303d3645a9e7e78ec6166327b431a4034a3b19b9d33334dc86a8 |
| LogPrimeBoxMesh | aa71d706a9f559e18fedfa77566012a310edc0db | 7fdf02d88c51ad3fe7e7c438a05834f01a5be40b7f168fc81daf74e9e9829137 |

Mathlib pin e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 and Lean v4.33.0-rc1, actual build 62eed1db4d67327ec8120be05f1a1b0847d74561. Neither old archive wide import, historic normalized-positive bundles, actual compiled archive binary blobs nor rank-six source is needed for this **first true candidate**. No Lean/elan executable on the current Dot shell. At present only source-ready, not M4-dispatch-ready without an existing/compatible project baseline. When verified existing imports are present set F027_SRC to `$SOURCE_ROOT/ImbalancedChen/F027V4ActualFifthCarrier.lean` and authorize only this narrow test:

```sh
set -eu
test "$(shasum -a 256 "$F027_SRC" | awk '{print $1}')" = \
  5425070e982791666abf174b2a645ba3de66cb22a14e5b145802e00d8a6c8eb5
export LEAN_PATH="$OVERLAY/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true -DautoImplicit=false --root="$SOURCE_ROOT" \
  -o "$OVERLAY/lib/lean/ImbalancedChen/F027V4ActualFifthCarrier.olean" "$F027_SRC"
leanchecker --verbose ImbalancedChen.F027V4ActualFifthCarrier
```

Require exact compiled types and clean #print axioms, dependency identity, then use the actual V4 archive member endpoints and immutable source owners (external finite Python). Do not overclaim this first import/validation: still attach mathematical hpre/h45 to the generic raw finite splice, exact ownCube row-record congruences and the finite cell sum to existing ActualPrimeOwnCubeIcoIntegral. The 19:30 source proof supplies these constructions; this round does not complete F027.bind, F027.rev1, or F037. Not a project-level pure-Lean numerical task.
