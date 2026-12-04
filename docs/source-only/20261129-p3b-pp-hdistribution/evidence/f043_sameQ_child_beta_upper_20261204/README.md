# F043 / F086: actual same-Q moving-child common-beta upper interface

Baseline: `a2d11287f50959c168122719c6779e20672b3b76`.
Phase I shared supplier; frozen 1106 coefficient appendix:
common presieve projection, sign-sensitive beta attachment,
actual quotient count, exact full-modulus totient mean.
C branch inspected: `e4d557814100cf0f0d960748fcb28ccdd996ce83`,
in particular P5ZU1011OriginalSameQSeed and
P5ZU1011OriginalSameQSeedMovingPairs.

Root:
`ImbalancedChen.P5Z.OriginalOrdinaryPresievedDensityComparison.exists_sameQ_child_presieved_upper`.

Reuse `exists_common_beta_ordinary_density_comparison` and
`OriginalOrdinaryPresievedQuotientUpper.quotient_upper`. One epsilon
and threshold precede N and all later actual moving child cutoffs z,
enumeration caps and parent multipliers m. Preserve L=Q/m.
Under the original prime ceiling (each prime factor of m is >=z),
the strict sieve-prime universe at m*N equals that at N.
This identifies the native density without identifying the native
Rosser coefficient with the common-beta coefficient. Every attached
support divisor belongs to the original full sieve-prime product;
it is coprime to m. Consequently the complete physical totient
denominator factors exactly. Both AP and centre terms are evaluated
on m*d and use the same actualSmallRoughRho, on its exact support.
The native upper density retains its physical L and z, with the
already-proved arbitrary density reserve. Nonnegativity of li(N)
is explicit.

This supplies the actual quotient-count upper inequality for
admitted children, not the long-modulus distribution estimate.
In particular, it does not bound the original raw native gamma AP
sum by a beta AP sum; the count upper estimate is obtained directly
from the manuscript's sign-sensitive majorant and density comparison.
C's Gamma7/Gamma8 source still requires the child geometry
instantiation (including centre/source-count correction as needed),
and a proof of the signed distribution estimate for the attached
moving-cutoff family. No edit to A/C branches, physical Q, original
density policy, frozen formulas or external input boundary.
F043 balanced complement, F084/F086 and hUpper remain open.
No complete frozen formula closures or numerical certificates.

Verification: P2 task 7938567e23134b83b413a2ced50d5999,
exit 0, elapsed 41.22041103700758 seconds,
peak RSS 6834196480 bytes.
Pinned Lean 4.33.0-rc1, Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Strict targeted command: lean -j1 -DwarningAsError=true -o
lib/ImbalancedChen/P3BActualSameQChildBetaUpper.olean
ImbalancedChen/P3BActualSameQChildBetaUpper.lean.
Strict named axiom audit and independent
leanchecker --verbose ImbalancedChen.P3BActualSameQChildBetaUpper
both passed. Root axioms: propext, Classical.choice, Quot.sound.
Source SHA256:
c26942d610d12eb275372a647a58a063ac4414d2bacb8f378b77f0f738e86a9d
Object SHA256:
3989615b52eea9896b668472a7822f0f8b8fd8e58a5b1cb3751716808043dcb8
No full CI or terminal DAG audit. No large new cache generated;
353 KiB object retained in isolated overlay. Worker GitHub Release
authentication unavailable; free workspace about 378 MiB.
