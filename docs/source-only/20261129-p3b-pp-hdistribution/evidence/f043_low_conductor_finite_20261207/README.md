# F043 low conductor finite owner reduction — 2026-12-07

Scope: S1 b=3/4, existing non-Brun Medium remainder only. No new axiom, new sieve family, change to original Q/rho or wide Brun cut, or change to frozen F043.
Base: 9c436d24e06ef400540da22fa7997564d1cf7507.
New module: ImbalancedChen.P3BActualTaggedLowConductor; namespace ImbalancedChen.P3BActualTaggedSmoothRemainder.

Accepted: lowDiscrepancy_pool_le, private betaMass_le, private lowOwner_le_active_pool.
The first uses the original auxiliary-SW low-conductor character bound with full physical modulus deletion parameter, count <= R^2, and divisor harmonic majorization to give R^3 E (sum |beta|) (1+log D)^4. The second gives 2V(1+log(2V))^2047. The third uses the exact small/rough product injection, active high-cell rank sign, and original tagged attachment to bound the low-conductor cell sum on each unpaid owner by the active physical modulus pool, with no extra tag multiplicity. modeLowRemainder uses the original owner bank and modeScalar.

Acceptance: lean 4.33.0-rc1 strict compile exit 0, 9.29s (task 00630e7f534a494989b727ba28a5798e); independent leanchecker exit 0, 7.20s. Targeted #print axioms for all three statements exit 0 (task 5ea1c574666b4a059cc6c62131f66634), only propext, Classical.choice, Quot.sound. Full transitive declaration scan timed out at 90s; no complete DAG claim.
Source git blob 695ecd4b9008367b92c0eddf4ab639cd62f60a4c.
Source SHA256 af4811a17923879bd329722709673b2b55ddb9b93c7d85c6d28b7e596488c710.
olean SHA256 4248925f169f7c86c9f142d6911be3cbb76794311f5656c677854aab77834933.
ilean SHA256 ba662d1ed715ba69a41c6aa955ade3abdb6984f3a3667cf860e3d86d46620e0f.
Local incremental archive /workspace/p2-migration-20261207/p0-replay-20261207/f043-low-conductor-finite-20261207.zip (165505 bytes), SHA256 37baae32f7a05e349a7a7aefcf0cd1547248c9095d259f415ea87bf4871e47dd. Seven payload hashes and zip integrity verified. Parent archive f043-wide-brun-20261207.zip SHA256 ed1bc9d68d72741ceb85c408d2e2c337f7f58d368d63550173addcb987ee6481. No Release upload or separate restore replay in this round.

Pending: eventual uniform bound on modeLowRemainder from actual Medium family auxiliary SW, ownerBank.card <= 13, modeScalar <= 36 log^2, scale comparison. Choose A=3B+2047+4+P+2 for conductor cutoff floor(log(N)^B); the original outer aggregation additionally costs log^14. First uniform compile failed on positivity and heartbeat normalization (cacf595d1090481ca3a03b7de03bcef3); two bounded algebra refinements timed out (da416768db4b4077b11245414d45baf7 at 180s; ec231a6cd5a3474793b4d5891ec4799e at 100s). Scratch sources retained only in isolated workspace log. Exact high/low discrepancy identity and original F043 consumer connection remain pending. Do not claim that the full small-conductor part of F043 has already been paid. F041 ClassicalInputs and non-Brun residual remain open. Complete new F formulas: 0; new numerical rows: 0.
