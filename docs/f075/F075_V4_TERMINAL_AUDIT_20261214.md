# F075 V4 — terminal dependency audit (2026-12-14)

Status: SOURCE_ONLY / OPEN. No accepted compilation, independent replay,
or full transitive axiom audit has been added by this round.

## Exact verification root

Source pin: 0773b2c88acc92a02525461762cefda10e8a7a20.
Root: ImbalancedChen.F075V4Acceptance.
Root blob: 859cbefc28df08ad585d42ecd52178eec386dc98.

The eight reachable F075-specific modules below were read back from this
source pin. Their source scan has zero occurrences of the forbidden proof
keywords. This is a bounded static audit, not a complete transitive
kernel/declaration audit.

| Module | Git blob | Immediate project imports |
| --- | --- | --- |
| F075V4Acceptance | 859cbefc28df08ad585d42ecd52178eec386dc98 | F075V4CertifiedCommonPhysical |
| F075V4CertifiedCommonPhysical | 80a64088a1862129fdb9876718db4644986c665a | F075V4RawCommonHistory; F075V4CommonPhysicalEach |
| F075V4RawCommonHistory | 14f8e0722d24056a1736ab688f54548dc462f108 | P5OriginalLowerGainBaseline; F075V4RawRev1; F075V4RawWeightedOddCells; F075V4RawLogTailScalar |
| F075V4CommonPhysicalEach | 3bae5a72fc1190f9b6cd424c2261f2f9859ea058 | P5OriginalLowerSourceTable; P5OriginalStartsRoundingWalls |
| F075V4RawWeightedOddCells | 092fa044c6018b9bb64fbdf7db6b2157758fd920 | F075V4RawFiniteArithmeticBridge; P5OriginalLowerGainOddIntegral |
| F075V4RawFiniteArithmeticBridge | e2176fee064d52453cea4907091ab5320ab17200 | F075V4RawRev1; P5OriginalLowerGainOddResidual |
| F075V4RawRev1 | e129d9ca3a872066536222a5013920ac5f0666ff | pinned Mathlib Dini and MathlibNt source series |
| F075V4RawLogTailScalar | 64e1d356fcada93cbde08dc77cbeeb7acd43016e | P5OriginalLowerGainFullLimit |

The normal ImbalancedChen.lean root did not import the F075 terminal
module; the existing CI's listed explicit additional targets did not
name it either. Hence ordinary core CI alone is not evidence of this
terminal module being accepted. No global root or workflow was changed.

## Repairs

- 4bcb8e2aa478f206e162b88052692690814afc2e: remove two overlapping
  declarations from the early F075V4OriginalSourceRestoreLimit candidate
  and import P5OriginalLowerSourceRestore instead; the remaining union
  proof uses the canonical slab argument order. The early union candidate
  is NOT on the acceptance root's import path.
- e5c875ba6a99390c51cae3853c4665de05e53cfd: replace the implicit continuity
  tactic in the Dini finite-sum premise with explicit induction on the
  actual odd source layers.
- 0773b2c88acc92a02525461762cefda10e8a7a20: add the dedicated acceptance
  root with twelve type exports and twelve axiom exports.

## Verification plan and observed state

The targeted task d819821efdd6454e95bb0609374c83b7 was submitted to the
9400F compile service and was queued at submission. The prior inspection
task a5db1777e21d4d45beecb7f5308cec83 was cancelled while queued by this
same session, without modifying other tasks.

The targeted task requires an existing source-matched checkout of the
pin above, a matching root blob, and a ready Lake dependency frontier.
It uses a no-build Lake preflight, then strictly elaborates twelve
project modules in dependency order into a temporary overlay and calls
leanchecker on F075V4Acceptance. Exit 42 records a cache/checkout
blocker, not an elaboration failure. No whole-project rebuild is allowed.
The command's axiom outputs still require inspection against the standard
allowlist propext, Classical.choice, Quot.sound.

Workspace Compile returned 429. The ordinary workflow at the source pin
did not provide a successful terminal receipt when inspected.

## Remaining mathematical and verification boundary

The finite continuous-source comparison is on the actual untruncated
arithmetic residual, not a separate theorem for a finite arithmetic
rank truncation. The exact manuscript ideal-domain/restore disjointness
audit, complete transitive source and external-input audit, and any
unseen downstream consumer compatibility remain open. The frozen V4
blueprint must be consulted for exact node acceptance criteria.
F043 same-coefficient signed PP and the downstream endpoint are not
proved here. Do not mark F075 ACCEPTED from this static audit or from a
queued task.


## Canonical restoration and final signed-tail boundary (2026-12-14)

The source-table policy is not an invented replacement for the original
old-fourth-exit splice. In the pinned source:

- `P5OriginalSourceBankRestoredSupport.sourceBankRestoredPolicyFromTable`
  is definitionally `restoredStartRetain` applied to the original
  `retainEven (compactPlan S table rho)`, the literal
  `restoreFamilyPick sourceBank`, and `restoreFamilyLevel` using the
  certified `qCap box (winningCode box)`.
- `P5OriginalStartsOwnCubeRestore.rawFullStart_restoration_eq` and
  `rawFullStart_restoration_finset` are the exact finite density
  replacement identities. The first says the old selected fourth-exit
  contribution is zero and the restored continuation contributes the
  actual prime reciprocal product times its gated lower residual density;
  unselected histories cancel. The second combines the disjoint sourceBank
  family against one common old policy.
- The W-inclusive source table is `originalLowerSourceTable`; its W
  candidate is explicitly index 32 and has its own selected-W supplier.
  The table's cap-three bound is conditional on the existing W-cover
  estimate and fixed mesh, not a new distribution theorem.
- `P5OriginalLowerSourceRestore.exists_originalLowerSource_certified_raw_gain`
  consumes the exact F073 source-bank integral floor
  5900940623085383187303 / 2^80 on that same source-table restoration
  policy. Its companion physical-density theorem preserves the same rho,
  beta coefficient, rounded policy and strict 299/500 level.
- `P5OriginalS1StartCount.exists_S1_grouped_starts_count_with_tailPP`
  is the next actual count consumer. It returns the same first-start
  `ra` and restored second-start `rh`, with the original 3:1
  multiplicity, and leaves exactly
  `3 * compiledTailPP(B,epsilon,N,cutoffA,tau,ra) +
  compiledTailPP(B,epsilon,N,cutoffH,tau,rh)` on the left. The source
  `P5OriginalStartsClassicalTail` explicitly says it makes no signed PP
  smallness assertion. This is the real remaining F043/same-rho signed
  distribution payment; it must not be hidden inside the physical-density
  estimate or treated as zero.

The dedicated terminal root now explicitly exports and axiom-audits the
canonical exact restoration identities, the source-table certified raw and
physical suppliers, the same-policy signed-tail decomposition, and the S1
count consumer, in addition to the 18 earlier F075 declarations. This
raises the static root inventory to 31 checks and 31 axiom print commands.
It remains a source-level audit until the root is strictly compiled and
independently replayed. The S1 theorem is an existing supplier and its
signed tail is still unpaid; therefore this update does not close F075.


## V4 same-witness S1 terminal bridge (source candidate)

Added `F075V4S1TailBridge.lean` and included it in
`F075V4Acceptance.lean`. The new theorem
`exists_f075_v4_S1_count_with_tailPP` composes, on one selected
`Ta,Th,m,e,rho,epsilon,tau` and the same rounded policies:

1. the V4 raw.rev1/raw.rev2 common-history witness, including the explicit
   six-gain finite-source comparison and `F075RestoreSeparation`;
2. the exact F073 rational restoration floor and the common physical
   coefficient minorants, unit bounds and strict 299/500 support;
3. the existing generic `eventually_grouped_starts_lower_with_tailPP`
   count supplier, instantiated with those same two physical policies.

The lower baseline is
`3*savedL1 + savedL2 + ordinaryStartChange - removedH248 +
3/32 + slantedRestoration`. Its lower bound by
`f075CertifiedFullBaseline` uses the original ordinary endpoint, the
second-start third-integral certificate, the other five nonnegative gain
integrals, and the exact F073 floor. The S1 count then gives

[
(B_{S1}-\delta)\,\mathrm{singularNormalization}(N)
+3\,\mathrm{compiledTailPP}(B,\epsilon,N,\mathrm{cutoffA},\tau,r_a)
+\mathrm{compiledTailPP}(B,\epsilon,N,\mathrm{cutoffH},\tau,r_h)
\le 3\Upsilon_1(N)+\Upsilon_2(N).
]

This is a genuine V4-to-S1 bridge on the same witness. It deliberately
retains the two signed `compiledTailPP` terms. It does not prove their
smallness, sign, or cancellation. Therefore it does not close the F043
same-rho signed distribution obligation or the final S1 endpoint.

The terminal root inventory is now 31 `#check` declarations and 31
`#print axioms` commands. The new module and expanded root remain
SOURCE_ONLY until strict compilation, leanchecker replay and inspection
of every transitive axiom output.


## Canonical raw-to-physical provider and strict raw.rev1 evidence

The terminal S1 bridge now uses `F075V4RawPhysicalCommon` and its
`exists_f075_raw_physical_common`, rather than making a second physical
coefficient choice. That supplier fixes the raw coarse tables, rho,
W-inclusive sourceBank history, restoration-separation certificate and
`F075RawHistoryCertificate` first; it then chooses one epsilon and one
tau for both actual starts. The physical side pays its delta/2 reserve,
while the raw certificate pays the other delta/2. The S1 bridge consumes
the resulting exact `ra` and `rh` and retains their signed PP tail.

A separate isolated Lean 4.33.0-rc1 replay has now strictly compiled
`F075V4RawRev1.lean` with `-DwarningAsError=true`; the reported axiom
set for its exported Dini/first-cube/`1<s` uniform declarations is exactly
`propext`, `Classical.choice`, and `Quot.sound`. This is only the
raw.rev1 module. The raw-to-physical provider, restore-separation module,
new S1 tail bridge, and full terminal root still require strict compilation
and independent replay.


## Scope correction and same-witness field audit

Source pin: aa3fc706759ee45b80c527d69ae2abdbcc423bd4.

The manuscript sv:physical-lower is a coefficient-level minorant and
independent reciprocal-totient density theorem. The downstream S1 count
and F043 signed PP payment are not replacements for this statement.

- 32ef440487f2f086e52f38946aa5482a793b8c21: the S1 numerical comparison
  requires the explicit second-start hypothesis; fix the order of
  fields returned by the raw/physical witness.
- 1a09be452f1c9ccbfb8712934981b47ed4d71d60: the canonical raw/physical
  witness now consumes the per-start physical supplier and returns
  both individual density reserves and actual carrier squarefree/
  target-coprime conditions along with the previous grouped conclusion.
  There is no new existential selection of the physical coefficients.
- cf7e03c8eeab50cb9b6d8f31d2d43c69d98dfb40: adjust the S1 consumer
  to the expanded witness.
- f4f9e5b0052641902d851171b59977af9a90f1d8 and
  4291c92d04d4bd0f10ac8ae030729eddde18184d: split the verification roots.
  F075V4Acceptance checks 25 coefficient-level exports and prints their
  axioms; F075V4S1Acceptance checks the 6 downstream exports separately.
  The latter imports the former, not vice versa. Qualify the original
  restoration supplier namespace at the coefficient-level root.
- aa3fc706759ee45b80c527d69ae2abdbcc423bd4: reuse the existing exact
  rough-product coprimality proof rather than reconstructing the
  prime-factor enumeration.

The previous run 49204980273 is still building its older source pin.
The updated coefficient-level root run 49207044521 is pending.
Neither run has supplied a successful F075 root elaboration or replay.
The above changes are SOURCE_ONLY. F043's signed remainder remains
an explicitly separate dependency of the downstream count; no
new PP estimate is asserted. No complete V4 blueprint archive was
available for a fresh exact node-by-node comparison.
