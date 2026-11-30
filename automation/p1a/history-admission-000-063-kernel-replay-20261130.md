# Original fifth archive history admission through block 063

Lean has verified 64 of 143 finite admission blocks covering 131,072 of the 292,633 ordered records in the original fifth archive. The accepted prefix ends at source index 131,071.

Blocks 048–063 passed local elaboration, named-module replay with the Lean 4.33.0-rc1 `leanchecker`, and a fresh theorem type and axiom audit. Each new theorem uses `decide +kernel` on its actual typed data block and depends only on `propext`. The cumulative receipt preserves verification rows 000–039 and recovers the already completed runs for rows in blocks 040–047.

Each new block uses the preserved statement from the original `P1HistoricalFifthTypedHistoryAdmission.lean` and the existing archived data module. The data source matches the revision used for the independent original NPY audit. The receipt binds the theorem, zero-based source index range, source and data SHA-256, proof object, and hashes of the verification logs. [Cumulative receipt](P1AHistoryAdmission000063VerifiedReceipt.json)

The remaining 79 blocks cover 161,561 records. The full archive dispatch and the compatibility of the extracted integer core with `P5OriginalHistoryGapCorner` are still needed by the actual history consumers. Dynamic Full87 ownership, signed gain, and the numerical reserve remain open. This receipt records local proof verification for the listed blocks. The clean build for PR #20 checks its separate pinned revision.
