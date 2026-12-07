# F031 exact original Q80 prefix blocks 0008–0015 — 2026-12-07

Baseline c7c090d197f0fcc31b03dce60788223d98ccc3f5, S1 b=3/4, F031 OPEN. Reused all eight prior source/object hashes and the existing checker; no mathematical definitions or production sources changed. One 512-row block attempt timed out at 95s without an accepted object. Reverted to the validated 128-row size.

All eight new blocks passed strict compilation and independent leanchecker, new row IDs 33793–34816, new grid intervals 1024–2047. Last prefix exact original Q80 pair (4357309510574715442850,4357309577822307367188), s=2.125. The actual integral bound is certified by BlockReceipt2.lean with fastPrimitive_sound. Total exact original grid coverage 2048/163840; new unique coverage 1024. Remaining 161792 intervals. Numeric leaf endpoints and S1/original formula closure: 0, 0/0.

Actual 128-row batch wall 97.915s; endpoint strict 1.93s / kernel 3.00s. DAG 512 project nodes, 14/14 required proof-value suppliers; standard axioms only. Per-block logs and source/object hashes in manifest. No project axiom or native_decide. G19 unchanged.

Reassemble 6 parts using cat archive-part-*.bin > F031-checked-prefix-0008-0015.tar.gz; SHA256 785b79845416c95eb6ff0b1d4e0948bc5b3ac8dbebe8a98c8c5bb74fe1d24807, bytes 1765345, 46 payload files verified after extraction including nine actual .olean files. Restore accepted predecessor overlays (including blocks 0000–0007) and pinned Lean/Mathlib, then extract this overlay; adapt lean-path.txt. No standalone recovery or Release upload claimed.

Resume from Block0015 and primitive0015 with explicit start grid 2048 and next block ID 16. Generator arguments: output directory, original producer path, width, count, start_block, start_grid. Use width 128, verify prior hashes, compile and replay only new blocks. Do not claim full table or leaf certification from prefix coverage.
