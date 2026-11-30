# Original fifth archive history admission through block 047

The finite history admission proof now covers 48 of 143 blocks and 98,304 of the 292,633 ordered rows in the 2026-11-06 archive. The last accepted source index is 98,303.

Blocks 040–043 and 044–047 passed Lean 4.33.0-rc1 elaboration, `leanchecker`, and a fresh type and axiom audit. Each theorem uses `decide +kernel` and depends on `propext` alone. The successful compiler jobs are `job_4726d30766e94ceba0205995e9300e2c` and `job_2949f6712f3a45c2b63e901dbcc5c871`. Their logs, candidate sources, data and `.olean` hashes were checked when preparing this receipt. Blocks 000–039 retain their existing acceptance.

The data blocks match the revision used for the independent full-archive NPY comparison (`8c7bf2ec31431010904c9f672ab46180896545a2`). The property is `rawKeyOrdered raw ∧ 0 < producerThirdGap400 raw` with the original integer definitions. See [the cumulative receipt](P1AHistoryAdmission000047VerifiedReceipt.json) for per-block data and proof hashes.

The remaining 95 blocks cover 194,329 rows. After their verification, `rows_original_history_admission` already provides the ordered dispatch in `ImbalancedChen/P1HistoricalFifthTypedHistoryAdmission.lean`. The extracted finite core still has to be tied to the full history module. Dynamic Full87 eligibility, actual signed gain, independent reserve and the P1.5 mean remain open. The clean-build run for PR #20 covers its pinned earlier revision.
