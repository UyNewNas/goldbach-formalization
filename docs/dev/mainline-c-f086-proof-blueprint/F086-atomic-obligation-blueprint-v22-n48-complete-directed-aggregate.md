# F086 V22 — complete n48 independent directed aggregate

Baseline 1e9beb7a8d64e12c87622b69d7cb95b93bde1346. Design only; no Lean source edits, no builds, no original witness identity claim. Reused exact V21 row evaluator, V20 Buchstab grid and frozen H248 data without modification. High-domain x indices 0..47 (high bins 48..95), each with all 19,600 weak ordered low triples. Low-domain coverage from V21: 249900 distinct weak quadruples, high-domain coverage 940800 distinct rows. Disjoint union covers original 1190700 ordered cells, ties retained with ordered moment formula. For implementation verify integer quotient in Lean rather than relying on Number rounding of bounded rational ratios. Selection heuristic on strict rectangles merely selects a valid branch; actual selected upper and lower reference are computed by directed integer arithmetic. Q80.
## Exact aggregate receipt
```json
{
  "kind": "high",
  "from": 0,
  "to": 48,
  "rows": 940800,
  "wins": 67796,
  "eligible": 93735,
  "total": "80143857538823036637356",
  "diagnostic": 0.02107785426667916,
  "hist": [
    873004,
    29651,
    0,
    0,
    0,
    0,
    10653,
    0,
    0,
    0,
    12731,
    0,
    14761,
    0,
    0,
    0,
    0
  ],
  "low": "54662295293760222781200",
  "target": "80143842587956428621808",
  "slack": "14950866608015548",
  "lowSlack": "2174724754601766",
  "highSlack": "12776141853413782",
  "totalDecimal": 0.06629344517132622,
  "slackDecimal": 1.2367066999016908e-8,
  "costUpper": "816855486891198911405150",
  "frozenUpper": "816855501842065519420698",
  "pass": true
}
```
Low original gain 54662293119035468179434/Q, high original gain 25481549468920960442374/Q. Frozen S48 = 80143842587956428621808/Q. Independent total = 80143857538823036637356/Q. Difference = 14950866608015548/Q. Reference C0 = 896999344430021948042506/Q, exact original reference integral bound from V1. Thus independent candidate upper = 816855486891198911405150/Q, original frozen B48 = 816855501842065519420698/Q. Numerical comparison passes by exact integer inequality; all original numerical target endpoints preserved.
## Receiver invariant and remaining work
The numerical inequality is for the original same minimum of actual switched and H248-enhanced eligible ordinary kernels. It is NOT a pointwise sieve assertion. To transfer it to the actual F086 count, reuse V8 finite positive partition/nearcap receiver, V19 actual closed-cell soundness, V10–13 real ordinary licence, V3/V5 positive U. For each fixed row the selected branch upper bounds the integrated eligible envelope; switch used on all remaining rows. All boundaries of strict affine gates and H table knots treated as in V8/V13; structural clamp 2 preserved. No replacement by ordinary unenhanced A. Prove finite partition/measure additivity and directed primitive soundness, then row sum comparison via streaming chunks (e.g. fixed 256/512 rows), no per-row theorem zoo, no native_decide. This is independent numerical witness; original archive remains unverified and no historical replay identity asserted. The actual mathematical suppliers F041/F043 and F023/F037, real seed and count, formal verifier and exact receiver terminal still not kernel accepted. Construction LOCKED / F086 DESIGN_OPEN. 
