# G3 S1 reusable actual Cauchy prefix — 2026-12-10

Status at observation: running; exit null. No new F/S1 root acceptance. Do not count prefix/tail as PASS without terminal receipts and actual clean axiom output. Base 3f1f7940f9303beaa8762d2f85c31e5c99bf1e78. No source mathematical changes or new assumptions; no changes to G19/C.

## Cost reduction and provenance
Read-only task b555743227ff45d8a59d30aa7cc8032f succeeded, verified exact input hashes (previous accepted ZeroCutoff.lean and previous repaired FullIntegral.lean), found no matching named reusable ZeroCutoff/FullIntegral .olean at depth 5. Lean 4.33.0-rc1 commit 62eed1db4d67327ec8120be05f1a1b0847d74561. Existing manifest SHA256 35a9ca6f6feae3af4b1a74b6ad185e6b723702d47cc1ed41f7952bf67f28a849.
Actual tail extraction verified by exact substring of accepted prefix in repaired source; contains target integrableOn_kernel_fullCell and not the earlier zero-cutoff limit declaration. Tail 17922 bytes rather than 257198 (93.03% smaller in source bytes, not measured time). Cache root /workspace/g3-s1-reusable-prefix-20261210.QkniD0, prefix ZeroCutoff.lean sha256 d31d653be3d38e8a23fe3b2fbbbd17669cec93aa924f77e37c1b3d3521147f8d, FullIntegralTail.lean sha256 d0926365db576e88d43a46d3c9d5fc4944d4ffbb5a359b36680891de2792d619. No complete transitive object provenance or independent checker acceptance.

## Supplier source audit
- ActualPrimeIcoCellTestFunctions (979fd9dd5ed72e3d2bae066daa1445f6f69c5fe2) imports ActualPrimePolyhedralTestFunctions (660ce6ca1a0da5065d32bb028509faf629d685fa), which imports AffinePrimeGates (b8ea72fe304d766673ad2df36a1d1091c41a4c4f) containing original measurableSet_primeAffineGateRegion.
- ActualExtendedThirdLowerFactorRegularity (83f78e305033deed4e1b1c19b9954391db30a2f0) imports ActualExtendedThirdOrderedIntegral (2914dfbae6dfc2efbf98f498e80f0f84def1ade4) containing original monotone_actualExtendedThirdLowerFactor.
Both initial modules are explicit imports of the accepted prefix. Source-level reachability, not an independently checked cache receipt.

## Actual task
8db6879a4b5a49c78da920a73211b8c2, 2 CPU, 6144 MiB, timeout 420s. Phases: one-time lean --root="$base" -o "$base/ZeroCutoff.olean" "$base/ZeroCutoff.lean"; check object hash, then lean --stdin import ZeroCutoff and #print axioms of actual zero-cutoff limit; only if successful run lean --root="$base" "$base/FullIntegralTail.lean". LEAN_PATH="$base:/workspace/c-f086-enhanced-seed-positive-base-20261209/lib:/workspace/g19-runtime/lib:existing Mathlib package roots". No repeated full replay unless actual prefix object fails. Prefix log and tail log written only within new scratch root.

## Output at observation
```text
CACHE_ROOT=/workspace/g3-s1-reusable-prefix-20261210.QkniD0
Lean (version 4.33.0-rc1, x86_64-unknown-linux-gnu, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
35a9ca6f6feae3af4b1a74b6ad185e6b723702d47cc1ed41f7952bf67f28a849  lake-manifest.json
d31d653be3d38e8a23fe3b2fbbbd17669cec93aa924f77e37c1b3d3521147f8d  /workspace/g3-s1-reusable-prefix-20261210.QkniD0/ZeroCutoff.lean
TAIL_BYTES 17922
d0926365db576e88d43a46d3c9d5fc4944d4ffbb5a359b36680891de2792d619  /workspace/g3-s1-reusable-prefix-20261210.QkniD0/FullIntegralTail.lean

PHASE_PREFIX_START

```

## Resume boundary
Poll the existing task before submitting anything else. If prefix succeeds but tail fails, reuse the emitted object only after hash and import verification; fix only the exact remaining missing original declaration. If both pass, verify clean axiom closure of integrableOn_kernel_fullCell and intended downstream consumer, then archive object through supported release path if possible. No new S1/F root status until actual terminal evidence. No claim of corrected variable-old mean from same-coarse integral.
