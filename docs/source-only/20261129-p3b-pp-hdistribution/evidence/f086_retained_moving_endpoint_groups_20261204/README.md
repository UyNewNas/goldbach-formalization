# F086: reuse all16 computed groups with retained moving-mark square gates

B baseline: `7c6c5a543feb92fddc695e74cb42539d5f025ae1`. C remote at inspection:
`6a8796eb4b1d69e813524115509fc238af772f96`.
Phase I shared F041/F043 supplier; original coefficient appendix,
selected-subset and W-capacity constructions, common beta attachment.
No changes to original coefficients, formula locks, A or C branches.

Roots:
- ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.retained_moving_selected_beta_groups
- ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.retained_moving_W_beta_groups

The previous actual_retained_moving_fine_endpoint_gates proves the
literal front full/selected squares, total-prefix tail squares, and
nu+60*delta cap on upper words enclosing an actual retained moving pair.
The existing ALL16 residual-only adapter asks for odd-position cubic
gates on its entire tail; this is not licensed for the two appended
marked primes. The new private moving_endpoint_support instead converts
the already proved full-prefix tail squares to the exact existing
wholeLabels / remainingLabels indexed supports, retaining all four
old front slots in the tail budget. It reuses front_log_squares,
remaining_take, sum_front_filter, endpoint_list_product,
log_squares_support and the verified mapped/append support lemmas.

For original15 use exactly SelectedRealWholeAtomGroups.groups and
the accepted selected_monomials; groups_partition establishes the
original occurrence permutation, including the full-vector repair.
For W16 use exactly OriginalWWholeRealAssignment.groups/out and
the existing actual_W_real_capacity_inputs and complete_correct,
followed by W_success_monomials, W_success_second_residue or
selectedPair_monomials according to the actual completed program.
W_groups_partition gives the original occurrence permutation.
The padded head/late-slot inequalities of the original W program
remain explicit prerequisites (not consequences asserted solely from
the previous square-gate theorem). No new grouping algorithm.

Attach the entire N^beta endpoint to the third group via the
existing third_factor_beta_cost. With beta<=delta/4 and
kappa<=delta/64, both programs give all three original monomials
with exponents 1-3delta, 2-3delta, and 2-4delta. The groups are
functions only of the fixed upper word, original policy, box/A
and levels, not of the actual primes. The exact previous endpoint
gate conclusions are the inputs; the actual retained-family root
and these new numeric roots have not yet been imported together
in one compiled environment. In particular no assertion of all
actual W fine words satisfying the additional original padded
head/order conditions, uniform mesh/rank coverage, tensor
coefficient constancy or signed AP estimate. The joint remaining
long consumer seedRetainedMovingPresievedLong remains OPEN.
No formula closure or finite numerical certificate coverage.

Reuse-first cost: P3 has the actual moving-pair proofs but not the
accepted ALL16 numeric provider objects. P2 has the latter already
built; use those exact declarations without a duplicate grouping
framework or recompile of the analytic cone. The new module is
an endpoint-licence adapter, not yet a merged dependency closure.
Phase II scope unchanged.

Verification: P2 isolated overlay
/workspace/line-b-f086-group-license-20261204-iw8Xia.
Lean 4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Selected-only task 219d9035e1074a118319a5e6a786c3ff,
exit 0, 33.67221729300218 seconds, peak 6931935232 bytes.
Final selected+W task b29bc9e0784f46aeaf2a0252c11e9b9f,
exit 0, 28.31637285699253 seconds, peak 6955503616 bytes.
Strict lean -j1 -DwarningAsError=true -o
lib/ImbalancedChen/P3BRetainedMovingEndpointGroups.olean
ImbalancedChen/P3BRetainedMovingEndpointGroups.lean;
strict named axiom audit and independent
leanchecker --verbose ImbalancedChen.P3BRetainedMovingEndpointGroups.
Both roots depend only on propext, Classical.choice, Quot.sound.
Initial module lookup failure repaired by symlinking accepted
dependency objects; notation parsing corrected without changing the
mathematical target. No full CI or final terminal DAG audit.
Source SHA256 f133f72cf6d38db14ca0be2f35dbf57259dcd1d0479bc37b05ce43ca9f7e111e
Object SHA256 f7c4d12b8e79e58ec8b9a2842bb7800771b1f5e973dc4b9f256757f30a7ecc7e
The object (956 KiB) and selected-only checkpoint are retained
locally. Release authentication unavailable; P2 free disk ~371 MiB.
No durable remote cache restoration claim.
