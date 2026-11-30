# P1.4 original historical admission: blocks 000–022 independently kernel-verified

Updated: 2026-11-30. Source: frozen 2026-11-06 original fifth archive. Exact original 143-theorem source file SHA256: `4733053a7ba50e68095e22446b9631734b1b1955f1998b6b2b9588a4901f2936`.

## Completed proof scope

- **23 of 143** original integer history admission blocks verified, covering exactly **47,104 of 292,633** ordered source records, original indices **0 through 47,103**.
- New block **022** passed Lean 4.33.0-rc1 elaboration to a real `.olean`, standalone bundled `leanchecker`, fresh `#check`, and `#print axioms`. Its only reported axiom is `propext`.
- The old clean-build resource budget was separately reproduced failing on `P1HistoricalFifthSavedDataBlock022.lean:11:4` with `maximum recursion depth has been reached`; the accepted branch resource contract restores `-DmaxRecDepth=100000` and `-DmaxHeartbeats=4000000`.
- Local compiler job `job_538c8141017140a8a8c25006a987a21d`. Blocks 000–021 remain recorded unchanged in `P1AHistoryAdmission000021VerifiedReceipt.json`.
- The actual integer property remains `rawKeyOrdered(raw) ∧ 0 < producerThirdGap400(raw)`, with the original eleven integer planes and original `gapMerge`. The proof is `decide +kernel` on the actual data block, not native reduction.
- Immutable evidence for block 022: Lean source `1c353b4e797d47aabc53578454ee6fa33130e722f3c5305e44b641ebb44b4c6c`, data block `4805bd173a63477f1cd9b8d77793ee487d9affde399cfb1ed0cc298f4678db7d`, `.olean` `191ee44f9ac5ca2207f8209a90a0df178453f6ed4827d4a0d07be374f5898c33`. Full per-block status is in `P1AHistoryAdmission000022VerifiedReceipt.json`.

## Still unproved

- **120 blocks, 245,529 rows** remain source generated but *not* kernel-accepted. The independent Lean theorem aggregating all 143 historical admission blocks to actual source indices remains open.
- Full87 dynamic Q3/Q4 parent/owner/action, original signed gain, independent reserve budget, historical middle, and P1.5 mean or P2.8 physical certificate remain open.
- The verbatim extracted finite integer core still needs a proper integration equality with the noncompiled full P5 history module.
- This receipt is local P1 compiler acceptance. It does not by itself certify the supplementary GitHub clean-build workflow or full P1 combined approval. Keep this PR in Draft and do not advance board status from this receipt alone.
