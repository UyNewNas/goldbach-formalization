# F031 V3.1 — recovered inputs and reader binding closure delta

Base c84144b9c5f9b7f02a9b9391f8744d2b8b9dcba2. Scope F031 only. DESIGN_SPECIFIED_VALIDATION_BLOCKED; production_allowed=false. No Lean build, new recurrence data, or production nodes.

## Recovered actual evidence
Existing inventory task 3344ae50234b4900beaf09edda66f453 succeeded. Read-only probe 820222e024c44f6a88837933ee856729 found archive and files, then exited 127 because python was absent. Follow-up read-only task 75919823afca458182d8bcc931b6641b used python3.
Archive /workspace/f031-checked-prefix-batch8-20261207.OMFHgW/F031-checked-prefix-0040-0047.tar.gz, 1722594 bytes, SHA256 dde8cae3fed540182ae959bf7bd3961629b99325ec72f31388195d80ff4c8742.
Contains all eight Block0040..0047 sources, objects, strict and kernel logs, BlockReceipt8 source/object and receipt logs. Every archived strict/kernel log ends EXIT=0; receipt strict log names F031CheckedRows.primitive6144_actual with only propext, Classical.choice, Quot.sound. Receipt olean SHA256 c9fc2cfb3484a601f87d77b37379903219b2818d9855031ebe5d363e4d4fd256. These are historical receipts, not a live reimport or verification of every dependency.
Candidate streams in /workspace/f031-atomic-blueprint-20261210:
- F031_D04_PREFIX_VALUES.jsonl.gz 7484297 bytes SHA256 eecd7d63c0ff176b66c128fbc6c409ab7e42db9470681cd5010e789c12ba6a50
- F031_D04_TABLE_NODES.jsonl.gz 10645453 bytes SHA256 6c3e5f28501d01faa585b60dcff4d314245bde287c2e436046fcd04bb6f06e70
- F031_V3_HISTORICAL_TABLE_READS.jsonl.gz 364080 bytes SHA256 49ad87190a44e492e15b973822d84015e93bf931323581cbc5edbd8da488743b
First historical read is i=25600, initial_prefix. First prefix is n=0 pair (0,0). First D04 table node i=32768 has Q80 initial value. These streams are candidate sources, not certified canonical readers. No new table nodes generated.

## Exact missing binding branches (design amendments)
Read RowBatchBinding, CanonicalRangeAssembly, CanonicalTablePrefixBinding, HistoricalTileBinding, PointPrefixProvider, Block443ProviderComposition design drafts at base. Preserve all their existing conclusions. Use the following explicit premises rather than implicitly accepting getD on a missing record.

A. Table demand i <= 32768:
Input i, hi, value v, v=initial, actual reader_initial canonicalT i hi. Output i <= 196608 AND tileReader canonicalT i=v by arithmetic and equality transitivity. This uses no tile lookup. For a direct actual-value catalog, use initial_prefix i hi. Mandatory representative test i=25600 (actual historical record), i=32768, then i=32769 (first noninitial). Do not coerce base keys into a negative tile offset.
B. Table demand 32769 <= i <= 196608:
Set b=(i-32769)/128, k=(i-32769)%128. Derive b<1280, k<128, idx b k=i by omega; require cur.size=128 and cur[k]?=some v (or size plus lookup equality with existing lookup semantics). cur=canonicalT b. Use tableRead_bind and existing tableKeys_bound after deriving the old check. Endpoint i=196608 gives b=1279,k=127.
C. Prefix demand 0 <= n <= 163840:
If n=163840 use b=1279,k=128; otherwise b=n/128,k=n%128. Require u.size=129 and u[k]?=some v, u=canonicalA b. For the optional duplicate representation k=128 in nonfinal tile, use PrefixBoundary A b and next tile k=0; do not infer equality merely from hash. Derive old getD equality by rewriting the some result; apply prefixRead_bind. At every internal boundary require both arrays size 129 and actual endpoint equality. Test n=0,127,128,163839,163840.
D. Catalog assembly:
For each table/prefix membership, join branch-specific membership proofs with memFacts_append. Prove exact catalog identity; duplicates may only be accepted if their value equality follows from the same canonical reader. Apply tableCatalog_sound/prefixCatalog_sound with canonicalReaders.1/.2. For missing demands return none, not fabricated zero. Guard literal array length before applying any lookup with defaults. Existing draft prefixReadCheck alone checks k<=128 and getD equality; absent zero can satisfy that local predicate if the array is short. This is an explicit shape premise for the fail-closed requirement, not a claim that the conditional theorem is false.
E. Numeric branches:
Use directIntegral_sound and the actual geometry/numeric booleans on the same boundRows; groupOfLocalChecks; chunkOfBoundBatches only after sourceCheck against actual original Bounds slice. DFS260 positive-path pilot not a substitute for negative/constant/zero representative branches; select actual rows from the frozen census before validating. Missing witness blocks design freeze. No synthetic data counted as actual coverage.

## Recovery order and gates
1. Verify archived object identity, original Lean toolchain and import closure; recover historical receipt chain including primitive6144_actual and actual historical99 table suppliers (distinct obligations). Reuse accepted objects; no recompilation until exact absent dependency is identified.
2. Inspect decompressed stream schema, counts, monotonic indices, values, missing/duplicate records, original manifests, and exact tile mapping. Hash source and extracted literal streams. Identity is evidence, not proof. No recurrence replay. Require exact canonical array identities and the already designed historical/new range proof providers.
3. Validate guards A–D with actual base, boundary and terminal reads and missing-key negative tests. Existing 46 DFS260 local tile checks and 24 Block443 batch schedule remain unchanged. No production instantiation until all pilot and typed coverage gates pass.
4. Root assembly remains 1426 batches, 61 chunks, 60 joins; 11290 rows / 91161 pieces; source charge 144428569432343675334761. First chunk rows_229.drop 18; drop-left joins 11049 and 11306. Final fullGroup uses originalRemainder_identity and fixedRows equality, followed by original consumers. No credit for source/sum alone.
5. Explicitly keep four original unconditional roots unaccepted until dependency-bound validation. No F037 or other formula changes.

Remaining blockers: canonical stream identity and full typed source binding, live import closure, representative pilots incl absent branches, and four original roots. Design is not frozen; no production unlock.
