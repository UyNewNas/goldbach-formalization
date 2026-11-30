# P1.4 Original historical fifth admission — verified blocks 000–017

Date: 2026-11-29. Lean v4.33.0-rc1; Mathlib pinned revision `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.

## Accepted scope

The original, ordered `cells.npy` typed archive has 292,633 signed64 source records across 143 blocks. We have independently compiled, replayed with `leanchecker`, and audited **blocks 000–017 inclusive**, covering **36,864 original records** (positions 0 through 36,863). The remaining **125 blocks and 255,769 records** are NOT yet kernel verified.

The existing original finite predicate is `rawKeyOrdered raw ∧ 0 < producerThirdGap400 raw`. All eleven signed integer planes and `gapMerge` were sourced verbatim from the pre-existing P5 historical gap source-only module into its isolated compiled finite core. Actual data rows and the exact statement are unchanged. Proofs use `decide +kernel`, not `native_decide`, and no `sorry`, new axiom, `admit` or `unsafe`.

- Previous receipt: `P1AHistoryAdmission000011VerifiedReceipt.json` (12 blocks).
- Newly checked blocks: `012`, `013`, `014`, `015`, `016`, `017`, each compiled to an actual `.olean`, separately replayed by `leanchecker`, and independently imported with `#check` and `#print axioms`. Each transitive axiom list is **`[propext]`**.
- All six verified in isolated P1 private compiler task `job_101e5e50099d4f199b1e3f62ac667749`, with a task memory cap 12,500MiB and observed peak approximately 9,731MiB. The earlier attempted two-worker task did not start because resources were unavailable; it yielded no proof credit.
- Source-only original 143-theorem file SHA-256: `4733053a7ba50e68095e22446b9631734b1b1955f1998b6b2b9588a4901f2936`.
- Machine receipt: `P1AHistoryAdmission000017VerifiedReceipt.json`, recording all **18 blocks**, their original data SHA, Lean source SHA, `.olean` SHA, proof status and job IDs.

## Unclosed mathematics

All data blocks beyond 017 require independent Lean kernel verification despite having code generated in the isolated scratch directory. The 143-block source-index **aggregation theorem** remains open; moreover, even completing it would NOT prove actual Q3/Q4 dynamic parent, original Full87 owner/action, signed gain, P1.5 historical middle/prime mean, P2.8 real density or either reserve.

Only a finite original integer-history admission subset has closed. The original NPY byte equality is an external audit, not a theorem in Lean. The original source-only P5 gap module remains uncompiled; compatibility of the extracted finite core with the eventual actual P5 implementation must be formally checked at integration.

Keep P1.4 **open** and this PR **Draft**. Do not overwrite the active P1–P5 working trees or update their board colors.
