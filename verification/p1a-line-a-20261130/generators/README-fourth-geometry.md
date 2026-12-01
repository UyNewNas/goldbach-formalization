# Original fourth archive geometry

`generate_fourth_geometry.py` reads the tracked 17-byte wire archive and its
original manifest. It verifies the whole wire digest, the digest of each of
the 247 segments, and contiguous coverage of 3,699,127 original occurrences.
Candidate hulls come from deterministic same-mask subdivision. Lean checks
each hull and then reads one 16-bit owner word for every original row in order.
The generator's integer calculations are candidate generation. Formal coverage
is measured from Lean verification receipts.

Generation requires Python 3.11 or later and NumPy. Verification uses the
repository's Linux receipt runner, Lean 4.33.0-rc1, and an existing pinned
Lean-path file and writable library overlay. The overlay must already contain
the compiled `ImbalancedChen.P1OriginalFourthPartitionedHullAdmission` and its
imports.

```bash
tool=verification/p1a-line-a-20261130/generators/generate_fourth_geometry.py
python3 "$tool" generate --repo . --out /tmp/fourth-geometry --segment 59 --blocks 1
python3 "$tool" verify --plan /tmp/fourth-geometry/seg059-b00-b01.json \
  --lib /path/to/existing/lean/lib --lean-path-file /path/to/lean-path.txt \
  --max-new-modules 1
```

Rerun the same verification command to advance by one fresh module. The
runner reuses receipts when the source, direct imports, toolchain,
object and replay logs still match. Remove `--max-new-modules` to continue
through the selected window. Generated module names include the original
segment and block numbers, allowing consecutive windows to share their
previously checked banks. Regeneration leaves identical sources in place and
rejects conflicting contents.

Generate a full segment by omitting `--first-block` and `--blocks`. Block
ranges use zero-based archive positions. A short final block has its exact wire
length. `plan-all` checks the input and inventories candidate groups across all
segments without writing Lean files. The `verified_rows` field is zero in a new
plan, and the verifier reports ranges from completed compile, replay and axiom
audits. A full-segment terminal proof concerns geometry admission.
