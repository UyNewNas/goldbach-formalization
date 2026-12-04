# Original G4 signed-word access: accepted checkpoint

- Pinned source baseline: `3a0b412c5a78d270207c5464e266c2a2c047460c`.
- Accepted source blob: `a4fe181f4c9cacb105547b3a01103b6f831dc394`.
- Strict Lean compile: 4.893 s, exit 0; independent leanchecker replay: 7.929 s, exit 0.
- Only the proof bodies of the original byte/word access declarations were repaired; declarations and original source data are unchanged.
- The theorem reads the original 632,104 x 11 signed fields, not a replacement archive. This is an exact reading-equivalence supplier, not a new integral certificate.
- F032-S1 and G4 actual integral lower bound remain OPEN. No new integral rows or closed F formulas.
- Local actual object archive: `/workspace/scratch/s1-g4-word-access-20261204/G4-word-access.tar.zst`, archive SHA-256 recorded in ARCHIVE_VALIDATION.json. The binary is NOT uploaded to a GitHub Release and an independent restoration test has not been performed.
- The verification environment reuses the pinned local import overlay. This commit is not a clean whole-repository build or a complete transitive source correspondence audit.
