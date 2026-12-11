# F031 V3.1 — canonical input census and actual branch coverage

Base b3a56e72b9f61b35f90566c47cf80463be8649cd. DESIGN_SPECIFIED_VALIDATION_BLOCKED; production_allowed=false. F031 only. No new recurrence computation or production Lean modules.

## Read-only results

Compiler task ee894309d62e4abab86e71180221f78c EXIT=0:
- D04 table 163841 unique records, i=32768..196608 inclusive. No missing, duplicate, conflicting, unsorted, out-of-range or wrong-width records. Uncompressed SHA256 3f75b7a4833513b28213dc8cc10c64cc36a710e089d0bbeb1c500551b6558933. Compressed hash 6c3e5f28501d01faa585b60dcff4d314245bde287c2e436046fcd04bb6f06e70 matches existing V2 manifest.
- D04 prefix 163841 unique records, n=0..163840 inclusive. Same zero anomaly counts. Uncompressed SHA256 c572c9b496e84c10e1c26dc6aa4c8070168beddec260bf6d517c26f1936a9b65. Compressed hash eecd7d63c0ff176b66c128fbc6c409ab7e42db9470681cd5010e789c12ba6a50 matches V2 manifest.
- V3 historical table read candidate stream 16385 unique records i=25600..41984; 9217 overlapping D04 records match exactly. Uncompressed SHA256 07120cdbda3ccac97a72bf0bab0714775f4a89bc946c322177721f6f4ef04392.
- Archived candidate coverage is complete, but its historical tag covers only i=32768..41984 (72 tiles plus anchor). V3.1 assumes historical99 through 45440, so tiles 72..98 inclusive (3456 records i=41985..45440) require actual accepted historical suppliers and exact candidate transport, not promotion by old tags or host comparison. Batch8 primitive receipt is a different obligation.
- Task 685c1878befe4d0e91649b4c59529f51 EXIT=0: all 47 DFS260 table and 24 prefix records from pinned DFS260_EXACT_CANDIDATE_INPUTS_20261211.json matched restored D04 files. No candidate value changed. Data identity is not TableSound/PrefixSound.

## Canonical construction contract, no replay

T(b)[k] := existing D04 table record at i=32769+128*b+k, for b<1280,k<128. A(b)[k] := existing D04 prefix at n=128*b+k for b<1280,k<=128. Use literal array extraction, not numerical recurrence recomputation. Define canonicalT/canonicalA by one shared set of local literal arrays and symbolic readers. Size proofs T=128,A=129; local extraction equality at each used index; prefix overlaps A(b)[128]=A(b+1)[0]. Source hashes are provenance; actual equality and local checks are Lean proof obligations. Table base i<=32768 from initial_prefix, never a fake tile. Final i=196608 maps b=1279,k=127; n=163840 maps b=1279,k=128. Prefix n=0=(0,0). For T demand require actual element plus existing lookup equality; for A demand require u[k]?=some v, from which getD equality follows by rewriting. No missing value allowed to count as zero.
- H: historicalTile_of_reader for b<99, then history_cut_agree.
- T: bound_batch_pass/range_single/range_join on b=99..1279 using localCheck_bind on exact cur,p,lag,u; no old TableBatch0099 replay.
- A: localPrefixCheck on b=0..1279, boundary equality on b=0..1278, h0; symbolic prefixTile_range and prefixAll_agreement. All same arrays.
- R: tablePrefix_from_ranges yields the actual two reader agreement conclusions, not only endpoint equality. Use tableCatalog_sound/prefixCatalog_sound on exact sparse demand lists. Existing numeric values remain unchanged.
- Canonical implementation can share local literal payload and proof object across every dependent row batch; do not create per-read global evaluation obligations. No claim that local checks have passed.

## Actual integral branch census

Scan 255357 V3 integral records using exact rational signs and endpoint comparisons, with row backreferences from V3_PIECE_LOCAL (task 685c1878befe4d0e91649b4c59529f51).
- Negative slope, nonzero support: 32. Witness I.000000, F031.R.02601.Z.005, paired.new.
  Args A=-1020109/8192000, C=7/2, l=409600/45661,h=204800/22803.
  s=A*h+C=2172311/912120, t=A*l+C=2176161/913220, a=-A=1020109/8192000. Dependencies Q.068847,Q.068945; expected pair (1777257898562675519551,1777261007212152922920).
  Atomic path: prove l!=h,A!=0,A<0,t>2 by rational decisions; bind both query values via queryO_sound; zipO_sound; sortedO_sound on s,t,a; integralO_sound on original A,C,l,h. Check exact pair by pairCheck. No sign reversal lost.
- Constant: 915. Witness I.000032, F031.R.02838.Z.008, paired.old. A=0,C=2,l=102400/11267,h=409600/45013; dependency P.130318; expected (0,0).
  Atomic path: l!=h,A=0; pointO at 2 (base branch) from rawPointO_sound, result must come from actual pointWith, not supplied arbitrary zero; constCalc floor/ceil on actual point result; mapO_sound, integralO_sound, pairCheck.
- Positive slope nonzero support: 237974. Existing DFS260 pilot retained. Additional witness I.000947 F031.R.09518.Z.006 core.new. No new numeric data required.
- Positive slope zero support: 16436. Witness I.001144, F031.R.11297.Z.002, fringe.old.
  A=100339/491520,C=-1,l=18432000/1292797,h=36864000/2560699; s=4939831/2585594,t=4964726/2560699 <= 2; no query dependencies; expected (0,0).
  Atomic path: l!=h,A!=0,not A<0,t<=2; sortedO returns some (0,0) without querying; sortedO_sound then integralO_sound. Distinguish no-read valid branch from missing required read.
- Zero-width and negative slope zero-support: zero instances in scanned candidate stream. Preserve generic branches; synthetic edge tests only, never count as actual row coverage.

Primitive queries: tail 39618 (Q.000000), partial 190728 (Q.000001), zero 86 (Q.007259, q=1063261/532514). Raw point records partial 545210 (W.0000000), mesh 205746 (W.0000004), zero 2 (W.0130318, a=2,b=1). No raw tail record in scanned raw stream; generic tail behavior still requires a representative rule test. Q tail uses A.163840 and T.196608. Q zero needs no input; interior Q requires prefix and exact three point values. W partial needs j,j+1, W mesh needs j only. Original provider drafts supply branch proofs; no new analytic assumptions.

## Pilot closure and production gate

For the exact whole rows 260,2601,2838,11297 select V3_PIECE_LOCAL by row id, integral_refs by id, then transitive I->Q/P->W->T/A demands, and log query consumers by row/axis. Cross-check actual frozen payload and original Bounds slice, not only derived census. Use same rows for geometry/numeric/sum. Existing task 62d63b1cb00e4ac485e5c4706c429e24 submitted for read-only transitive demand census; result not yet returned when this delta is written. No proof credit.
For each pilot instantiate exact local catalogs and guarded reads, prove GroupFacts via groupOfLocalChecks and actual source transport. Separately test synthetic missing-key rejection and zero-width generic branch. After DFS260/branch pilots, validate Block443 24 batches, first drop18 and multi-tile boundary. Preserve 1426/61/60 schedule, 11290 rows and original four unconditional roots; no proof expansion or production unlock until typed validation and root supplier coverage.
