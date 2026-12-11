# F031 V3.1 — source-tree and batch-instance design gate

Scope: F031 only. Design baseline 5ba08248e91663310fc83af9c595774be77866b4. No production Lean changes or acceptance. State DESIGN_SPECIFIED_VALIDATION_BLOCKED.

## Host-side audit performed
Read ACTUAL_ROW_GROUP_SCHEDULE_20261211.json, TYPED_GROUP_ASSEMBLY_DESIGN_DELTA_20261211.json and FullRowSourceTreeAssembly_DESIGN_DRAFT.lean from that immutable commit. Checked all 61 chunk intervals and all 1426 batch intervals, offsets, sizes (1..8), integer charges and piece totals, and compared all 61 imports and 60 ordered source join triples and literal charges to the schedule. Every child has exactly one parent except the root 11306. Root interval [18,11308), 11290 rows, 91161 pieces, charge 144428569432343675334761. No failures in these checks. This checks schedule/source-draft consistency, not equality of original Lean values, correctness of payload, or kernel acceptance. The payload manifest SHA-256 22e5558e9975516baff8c5221c0372755137e81be7500ee6a9e3233fb7a2e115 is still not independently recomputed in this round.

## Concrete batch instance contract (design, not emitted)
For each existing schedule group ref and batch offset use key (ref,offset), not row ID alone. Input: exact frozen payload slice by absolute DFS interval, actual original Bounds slice, canonical table/prefix reader equalities, exact demand extraction per row piece, checked local log records, charge from schedule. Output: GroupFacts on the *same* boundRows list. The following substeps instantiate the existing R.G contracts; labels below are design roles, not additional mathematics.
1. Bind entries: retain original source order; compare actual Bounds (not just ID/hash); preserve payload bytes and exact Q80 integers; reject length or key mismatch.
2. Extract table and prefix read demands from the original directIntegral branch for each piece; include all point/prefix/integral and log keys and exact expected values. Partition keys by canonical tiles. No new recurrence table or numerical recomputation.
3. Apply tableKeys_bound to each demanded table tile using canonical identity, local tableReadCheck, and bounds; prefixKeys_bound analogously with PrefixBoundary and prefixReadCheck. Combine membership facts by memFacts_append. Include explicit sound base-range handling from canonical reader providers; do not substitute getD defaults for missing keys.
4. Build exact TableProvider and PrefixProvider using only these checked entries; obtain TableSound and PrefixSound via existing soundness adapters. If the actual definitions require a different catalog interface, record exact missing signature and block rather than assuming it.
5. Validate log records via checkLog and logCatalog_sound. If using integral-catalog path instead of directIntegral, discharge Q05.ENTRIES per entry (duplicate keys cannot be inferred sound from first-match lookup alone).
6. Compute geometryCheck and numericCheck booleans on same boundRows under those providers, discharge bounded ordinary kernel decisions; sum Row.upper equals exact batch charge via bounded integer equality. Apply groupOfLocalChecks from RowBatchBinding to obtain GroupFacts. No axioms/sorry/admit/native_decide/unsafe. A missing soundness adapter or failed check is a blocker, not an accepted group.
7. Join contiguous batch groups in original order using groupAppend; prove source equality to original chunk once by chunkOfBoundBatches and sourceCheck (actual original slice), not to generated copy. If batches use separate catalogs, GroupFacts abstracts over them after local soundness is established. Required output names xs<ref>, facts<ref> in V31RowChunk<ref> with exact types consumed by FullRowSourceTreeAssembly. First chunk uses rows_229.drop 18.
8. For the 60 original joins use existing groupAppend/groupTransport. Special drop-left joins 11049 and 11306 use actual length_229 and length_11049 plus source_drop_left. Final transport uses fixedRows definitional equality and originalRemainder_identity, then all four original consumers.

## Quantitative consistency
S_remaining = 144428569432343675334761; S_whole = 144431295236735014372135; difference = 2725804391339037374. With denominator 2^80, the cross-product gap 11960259849166 * 2^80 - S_whole * 10^14 = 15937417283446220104811628128649216 > 0 (host integer calculation only; the original first-18 contribution and root equality still require Lean suppliers).

## Freeze gate
V01: independently verify payload hash and live historical objects including missing Batch8 receipt IDs 40..47; actual historical99 transport remains a prerequisite.
V02: validate canonical reader/advance and provider bindings in dependency order; no new production nodes.
V03: DFS260 and Block443 representative binding-inclusive pilots (Block443 187 rows) plus first chunk drop18 and a multi-tile boundary; prove exact GroupFacts, not just source/sum.
V04: measure strict elaboration/kernel resource costs. Only contiguous subdivision of batch is permitted if resources fail; preserve source order, charge and complete coverage.
V05: generate 1426 concrete batch instances and 61 chunk interfaces from the existing schedule once V01-V04 succeed; validate mapping from exact original DAG propositions to accepted suppliers or explicitly superseded V3 implementation traces (not falsely accepted). The 60 joins and four root drafts exist but remain uncompiled. Design is not frozen until typed coverage and representative validation pass.

No legacy TableBatch0099, no regeneration of the 151168 remaining legacy table nodes, no V3 production construction, no F037/later analytic target. Existing accepted generic theorem count 44 is historical, not re-accepted here.
