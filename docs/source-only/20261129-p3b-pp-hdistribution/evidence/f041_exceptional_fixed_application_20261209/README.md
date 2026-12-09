# F041 / S06 — original fixed-level exceptional sieve application

2026-12-09. S1 b=3/4; unchanged F041/F043 -> hUpper. The original Pascadi Theorem A bound at max(1,z/L) for both signed cusp-one rows remains explicit. No external theorem body or actual common spectral basis is asserted proved. No new axiom, changed frozen formula or extension to S2.

## Actual proof and consumer

- Production `ImbalancedChen/Part3ActualExceptionalFixedApplication.lean`: commit 047953c20f42f981ee8c4798747e17dca91055c3; blob f77ce6b4c13159112f5a301a7a8b9f6668464d05; SHA256 ecc3c2bd00526ee68981b37bf3338d0d8e2cae9685c83d7919a84ea381ea4af7.
- Acceptance-only `src/ExceptionalFixedApplicationCheck.lean`: commit 779a6fd1a07021b05793452060194ba68ba7fe8b; blob e0fea024f8972280e57735797e8780e1a6781d11; SHA256 2abb00e2a2d4caff8bacf3ef6377426fc598f7319127514b6655f2fc9f713429.
- GitHub read-back exactly matches both compiled sources. Original F041 consumer blob 3176576378d6e4c145794a96984889b78229c589 unchanged.
- `exceptionalFixed_of_full_classical` reuses S05 `zero_extension_sum` and `zero_extension_norm` on the same support J. Converts original filtered Sigma sum into level sum, restricts to singleton z by nonnegativity. No new factor, preserves sign, weight, cutoff and constant. Acceptance check replaces original applied S06 premise with full fixed-level classical bound and invokes original `f041RestrictedMedium_of_classical_spectral_inputs` with S05, S06 and S07 applications on identical parameters. The raw bounds on the same actual family, including both signs, remain external inputs; no proof of negative-sign automorphic applicability claimed by this adapter.

## Actual validation

Lean 4.33.0-rc1; Slava's Compile Env, /workspace/b-f041-exceptional-fixed-20261209-r1; inherits accepted S07 and S05 parent caches, no dependency rebuild. First build failed on an untyped RHS placeholder; second build used the exact original RHS without changing theorem type. Strict production task 31a1d76ad3b8495a9990de3b4cb259ee exit 0, 6.8304 s; consumer task 0850bb84ee7d4c08af3194d37f58d54a exit 0 in its compile record, 6.8623 s. Both used /opt/lean/bin/lean -DElab.async=false -DwarningAsError=true with -o and -i. Object hashes respectively f29e146541c88b5e928da1c6fb065acc729ac2d63c7b68f3bf78466db0bb0c2e and ee62ad573b3983bb0e52d4d9f41f690a08cd0253f3bd866128f0bba06ea6ddf1.

Serial leanchecker task 9f0ccb40e6114a3dac0a0f3e49981cf7 succeeded, production 14.91 s, consumer 14.19 s, both exit 0. #print axioms for both declarations: propext, Classical.choice, Quot.sound only. No new complete declaration DAG census.

Local archive f041-exceptional-fixed-20261209.zip, 176467 bytes, 14 entries, SHA256 fb756355e799b7eee0e752d315ae598d05e1c644c2156055622bcfafc2ddccb7. Contains four actual .olean/.ilean objects, sources, logs, checksums, inherited search path. Zip integrity passed task d56f88d8aa334b379aea7aa9cf2ce047. Fresh extracted restore task e455f67095c74f24bbc297af0f070f7e succeeded: all six hashes matched, imported both objects and repeated both axiom checks with parent caches. Release upload not performed; archive is not standalone and parent cache must remain available.

## Terminal delta

- Before: applied S06 field assumed, S05/S07 applications already accepted.
- After: original S06 finite support and level-filter application supplied by verified proof, and original F041 consumer compiles with all three original large sieve applications. Full raw classical bounds and their actual shared-family applicability remain explicit. S01 geometry trace, other original unbound fields, Above remainder and hUpper remain open.
- New necessary application ancestor 1, private consumer check 1, finite numerical coverage 0. New original F formula closures 0, new S1 terminal closures 0. No changes to original contract, external-input ledger status or frozen formulas.
- Next indispensable action: actual common spectral family / signed trace and classical applicability. Do not repeat S05/S06/S07 finite support applications or build extra wrappers. S2 unchanged.
