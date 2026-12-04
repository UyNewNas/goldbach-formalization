# F086 / F043: actual retained moving-pair common-beta upper count

B baseline: `49510c2ba37e35df008f3cc641d8ff7285820ad2`.
C source anchor: `7275aa993f357bea88a06c8335ffc722abc2f9bb`,
`ImbalancedChen/P5ZU1011OriginalSameQSeedFeedbackCounts.lean`
(Git blob 6dbde82c8b557101f21a692138aea71c09dfc342).
The C remote advanced during verification to
`a5fae5e0e25f444783d512f007861f79358bba41`, adding singleton feedback
results; no C branch changes or merge are made here.

Root:
`ImbalancedChen.P5Z.U1011OriginalSameQSeed.exists_cell_moving_retained_presieved_upper`.

The exact existing F086 consumer is the sum of movingRemainder on the
ordinary cell, with the extracted feedback pairs removed. Use
seedRetainedPairComplement true, retainedPairTheta_split,
retainedPair_centre_le, moving_remainder_le_retained, the actual
movingPair_child_geometry and the existing moving-pair integral upper.
The prime ceiling on all six marked prime factors follows from the
same-Q cell row bounds and the original pair windows. Thus the actual
strict sieve universe at m*N equals that at N, and each attached
divisor is coprime to the full marked prefix m.

The original C clean count includes prime outputs dividing the centre,
while the earlier quotient-source upper in B deletes them. Instead of
assuming the two AP normalizations coincide, use the actual inclusive
sieveCount_eq_prime_indicator_sum and physicalPrimeSum_eq_density_add_remainder,
with the original literal-li normalization. Reuse
exists_common_beta_ordinary_density_comparison and the actual
sign-sensitive majorant. The common beta is chosen before N and all
children in the fixed cell, with beta < betaMax, beta < 1/8,
beta^2 <= a/20 and level+beta < 153/256.
The native density bound and attachment reserve jointly cost at most
(1+epsilon) times each original child Theta. Extracted feedback mass is
subtracted exactly once; the existing noncoprime-mark centre error is
paid by the separate positive reserve.

The only signed AP term in this new count bound is
seedRetainedMovingPresievedAP on the actual retained family, all complete
moduli m*d and the same attached coefficient. This does not claim
a bound on the old native signed sum by the attached sum. The
attached full-modulus signed estimate (including its BV short payment
and analytic long part), its explicit coefficient factorization
licenses, and any remaining simultaneous finite-cell beta choice
remain open. The original F043 balanced complement remains open.
No new external theorem, frozen formula closure or numerical coverage.
No Phase II changes.

Verification in isolated P3 overlay:
 /workspace/scratch/line-b-f086-moving-presieved-20261204-d3OIO6
with the existing C compiled dependency overlay
 /workspace/scratch/f086-pair-complement-v1
and its pinned Lake environment (Lean 4.33.0-rc1, Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1).
Imported C feedback-count object SHA256:
 eca61cfcfca4507c2c75ae78e42e98f676fb6709efffbe9ede5ae58a4f5bd868.
The imported cache was reused, not rebuilt from every pinned source.
The working file's earlier hash-object reading differed from the
pinned Git blob; exact transitive cache-to-source byte identity is
not asserted. The new verified source itself is byte-for-byte exported.

Strict targeted command:
 lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BActualRetainedMovingPresievedUpper.olean
 ImbalancedChen/P3BActualRetainedMovingPresievedUpper.lean.
Task 20b7f476c60246f0a798a1c83b3bb175 compiled successfully and its
strict named axiom audit passed in 24.815 seconds (whole invocation);
the subsequent leanchecker invocation failed because lean was absent
from PATH. On the exact same object, task ea2535e0aae449ac98fc6dcfdf961496
with pinned bin prepended to PATH succeeded (exit 0, 12.509 seconds),
independent leanchecker --verbose replay passed. Root axioms:
 propext, Classical.choice, Quot.sound.
Source SHA256:
 64fb2aa10d9995560ba70c7b79fbcef37cdede43c1ed179a8fd37f488c14b90e
Object SHA256:
 883891aa511432b12a81198049a0ca6e349ebc2597545878fc8a49151aae7abb.
Earlier attempts failed on missing overlay imports and local Lean
rewrites; no statement changes were made in the successful repair.
No full project CI, terminal DAG audit or memory benchmark claimed.
New object about 939 KiB retained locally; GitHub Release upload
authentication unavailable. No existing verified cache deleted.
