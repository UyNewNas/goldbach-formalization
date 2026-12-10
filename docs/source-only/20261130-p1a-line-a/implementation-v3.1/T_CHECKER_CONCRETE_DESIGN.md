# V3.1 T checker — concrete construction contract

Status: FROZEN_T_DESIGN_READY_FOR_GENERIC_LEAN_CONSTRUCTION (not production data acceptance).
Parent implementation design ff168dcfe45e46ee6492ae4ea3cbf48ba4b3d21c; contract 327bbf4f211dcc7821be0e7fc2d1184e91ff05da.
Original mathematical graph remains 753e8b46bd6d127cf01ccbccab2162d8af11e42e208f223e93012e6051a4e472. No legacy TableBatch0099.

## Exact implementation inputs
Import P2OriginalCompactPrimitive2DCheckedRows (verified overlay), existing initial_prefix, table_step and HistoricNode DecidableEq. Use original update, never reduce tableArray.
Tile width 128; 1280 tiles; first table index i=32769. Tile b local k represents i=32769+128*b+k (k<128). End of historical accepted prefix=45440; 99 tiles numbered 0..98. Remaining tiles b=99..1279. Lag g=16384=128*128. Every tile carries exactly 128 HistoricNode values. Existing literal values unchanged.

### T1.1 — generic three-read congruence
Inputs i>32768, readers r,s, three equalities at i-1, i-16384-1, i-16384.
Output update 16384 i r=update 16384 i s.
Proof: unfold update only; simp only if_neg derived by omega; rw three read equalities. Do not use private update_congr_prefix.

### T1.2 — local reader and exact address
Define reader (tiles : Nat → Array HistoricNode) (i : Nat) : HistoricNode :=
 if i ≤ 32768 then initial else lookup (tiles ((i-32769)/128)) ((i-32769)%128).
Define cur (tiles) b := tiles b; prevTail := if b=0 then initial else lookup (tiles (b-1)) 127; lag := if b<128 then #[] else tiles (b-128); lagTail := if b≤128 then initial else lookup (tiles (b-129)) 127.
At k<128 define p := if k=0 then prevTail else lookup cur (k-1); u := if b<128 then initial else if k=0 then lagTail else lookup lag (k-1); v := if b<128 then initial else lookup lag k.
Local step uses update with reader j := if j=i-1 then p else if j=i-16384-1 then u else v.
Output separate address equalities:
- reader i=lookup (tiles b) k.
- reader (i-1)=p (b=0,k=0 initial; k=0,b>0 previous; k>0 current).
- reader (i-16384-1)=u (b<128 initial; b=128,k=0 initial; b>128,k=0 lag previous; b≥128,k>0 lag).
- reader (i-16384)=v (b<128 initial; b≥128 lag).
Proof each branch: split on k=0 and b<128 or b=128 as relevant; omega proves nonnegativity and constant-divisor div/mod equations. Use simp only with explicit conditional and index equalities. No tableArray reduction.

### T2.1 — finite local check
Define LocalTileCheck b cur prevTail lag lagTail : Bool :=
 decide (cur.size=128) && (if b<128 then true else decide(lag.size=128)) &&
 (List.range 128).all (fun k => decide (localStep b k cur prevTail lag lagTail = lookup cur k)).
Use only actual cur/prev/lag/lagTail literal data, no global reader reduction in concrete checks. (Optional default initial never used on valid lookup; size proof + k bounds.)
Output check=true → ∀ k<128, localStep ...=lookup cur k. Proof Bool.and_eq_true, List.all_eq_true, List.mem_range, of_decide_eq_true. Proof does not depend on any numeric actual values.

### T2.2 — generic tile semantic transport
Inputs LocalTileCheck b (tiles b) (prevTail tiles b) (lag tiles b) (lagTail tiles b)=true, k<128. Output reader i=update 16384 i reader. T2.1 gives local equality; T1.2 identifies output/three operands; T1.1 connects original update; triple reader selector branches distinct by omega. Equality orientation: reader i = lookup cur k = localStep = update original reader.

### T3.1 — global agreement
Inputs n≤196608, historical cut c≤n, c≥32768, hPast: ∀ i≤c, lookup tableArray i=reader i, hStep: ∀ i, c<i → i≤n → reader i=update 16384 i reader.
Output ∀ i≤n, lookup tableArray i=reader i.
Proof strong induction i. i≤c uses hPast. Otherwise table_step i hi hn; T1.1 for three strictly smaller indices by induction (all ≤n); rewrite hStep i. This theorem independent of concrete data. For b≥99 and i>45440≤196608, set b=(i-32769)/128,k=(i-32769)%128; division/mod reconstruct i, b≥99,b<1280, use T2.2. hPast remains explicit until T4 proven.

### T4.1 — historical adapter design
Use prefix0071 (cut41984) and previously accepted table_i declarations (41985..45440), not recompilation. Convert existing reader/literal equations to the tile reader via bounded per-tile equality (Fin cases or List all equality), import only necessary existing objects. Historical adapter may require checking data equality, not recurrence. Aggregate per-tile coverage and prior source/object hashes. Do not add historical assumptions. No new table_i declarations.

## Concrete pilot gate
After generic theorems pass strict+independent kernel: choose tiles b=99 (i45441), 127 (last before i49153), 128 (first actual lag), 1279 (last), check exact input slots from frozen D04_TABLE_NODES. Include initial/previous boundary b0 synthetic or already verified source; include deliberately wrong output and bad data length negative cases. The pilot local recurrence checks do NOT certify global table_i for b128 or b1279 without T3/T4. Test 1/2/4/8 adjacent tiles in single data-only/check module, no prior chain import. Capture wall/RSS/object bytes and compare with old 64-node module. Keep 128 tile width fixed; change only number of tiles per proof batch if resource limit. No production rollout until full V3.1 D1/D2 and coverage audit. If generic proof fails due a missing input, revise this design locally rather than adding scope. 
