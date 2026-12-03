# F041: actual full-cusp packet aggregation and Fourier return

Baseline: `62796be0664af22f64d87345201fa10f56c5adda`. Branch: `codex/line-b-m001-actual-s1-20261201`.
Phase I shared F041; frozen 1106 analytic appendix, ana:packet-coefficient,
ana:spectral-polynomial and ana:returned-polynomial.

Root: `ImbalancedChen.Part3.M001.f041ActualBeta_signedPoissonBlock_return_of_fullCusp_packet_estimates`.

The preceding FourierReturn theorem is valid with its literal finite
modulus-mode premise, but that premise is not the complete geometric
Kuznetsov input. The separated spectral test can be nonzero outside
the smoothMajorantCarrier of the original amplitude. Preserve the
preceding declaration and verification history; use the full-cusp
supplier for the manuscript route. The present theorem uses the
literal full-cusp series, including the inverse cusp phase, the same
common positive frequency interval, and actual signed beta fibres.
Every nonzero key belongs to exactly one packet, by the existing
unique smooth/coprime divisor theorem. The complex row sum is
partitioned exactly, and the existing squared mass partition is
used to pay the improved term once. Finite Cauchy over the packets
retains the explicit factor card(E). The existing Fourier coefficient
budget and (24)-to-(25) return supply both normalized bounds with
K*card(E)*x^epsilon and the original cutoff factor x^(2 eta).

Direct reuse:
- f041ActualBeta_signedPoissonBlock_hasSum_fullCusp
- f041SignedDyadicBetaCarrier_subset
- f041_existsUnique_smooth_coprime_divisor
- f041ActualBeta_coprime_packet_mass_partition
- actual_uniform_weighted_l1
- f041_occupied_signedPoisson_fourier_cost
- f041ActualBeta_signedPoissonBlock_return_of_eq24

Remaining: actual full-cusp per-packet geometric estimate using the
compatible classical spectral identity and estimates, including the
regular discrete/continuous and exceptional parts, and uniform
subpower payment of card(E) and input constants. The latter needs
actual physical length caps and the smooth divisor bound; it is
not assumed absorbed here. No F041/F043/hUpper or terminal closure.
No new axioms, placeholders, or external spectral theorem proof.

Verification: pinned Lean 4.33.0-rc1, Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. P2 targeted strict
compilation with existing dependency overlay, named axiom audit
and independent leanchecker replay, task
e9937238dd2f42cfa75987d5d72c930d, exit 0,
60.99077614299313 s, peak RSS 6660878336 bytes.
Commands (with existing LEAN_PATH overlay):
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4FullCuspPacketReturn.olean ImbalancedChen/P3BM001ActualSquareE2W4FullCuspPacketReturn.lean
lean -j1 -DwarningAsError=true Audit.lean
leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4FullCuspPacketReturn
```
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA-256:
`9ec64be7d1cc1159e76949e2f51d4dcf2a2722eca05f2a93f416de8e97796357`.
First strict attempt hit the existing heartbeat cap at positivity;
explicit nonnegativity proofs and a direct HasSum congruence resolved
the elaboration without increasing the cap or changing the statement.
Full root DAG and CI were not run.
