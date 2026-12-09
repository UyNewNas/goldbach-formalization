# F041: S06 and spectral gap do not by themselves pay S07

2026-12-09. S1 b=3/4, unchanged F041/F043 -> hUpper. Mathematical diagnostic only; not a production Lean proof or a counterexample to the manuscript. No changed F statements, external contracts, or ledger status.

## Exact consumers
`P3BM001ActualMediumClassicalSpectralReturn.lean` blob 3176576378d6e4c145794a96984889b78229c589: `ClassicalInputs.exceptionalFixed`, `gap`, `exceptionalAverage`. Lines 386 and 401 independently invoke the fixed and averaged fields. `ImbalancedChen/Part3ExceptionalWeightExtension.lean` blob 3d187ff52e47eafebe9d74302a01f67948232c5c defines tau and threshold. `Part3ExceptionalWeightGeometry.lean` blob ffe0b0e4b2d1bb50b81cfaa64464e8a8f44d9dd0 supplies levelEnergy and the original interval partition.

Source: Pascadi arXiv:2404.04239v3, Theorem A (1.4)-(1.5), Theorem J (3.34)-(3.35), https://arxiv.org/html/2404.04239v3. The former permits X=max(1,z/L); the latter at infinity permits X=max(N,Q^2/N). The source application was already audited on 2026-12-08; this note adds an abstract non-implication diagnostic only.

## Countermodel to dropping the independent averaged input

Fix 0 < delta < 7/64, which includes the actual F041 choice. Put tau0=7/32, lambda0=975/4096, so tau(lambda0)=tau0 and the exact gap holds.

For each dyadic T=2^k, k>=1, and each integer level T<z<=2T, take one abstract exceptional label, eigenvalue lambda0, and both signed cusp rows equal to T^(-1/2) on T<|n|<=2T and zero elsewhere. At levels z<=2 take no labels. Each z>2 belongs to precisely one such dyadic interval. This is one family of abstract rows for all levels, not an actual automorphic family.

For any L>=1/2, finite J contained in (L,2L], sign s=+/-1, and complex b, Cauchy-Schwarz gives
|sum_(n in J) b(n) RE_z(one,s*n)|^2 <= sum_(n in J)|b(n)|^2
because the total squared row mass on positive integers is exactly 1. If the row intersects J, then L>T/2, z/L<4 and zL>=1 (T>=2). Hence max(1,z/L)^tau0 <=4^tau0<2. The original fixed bound holds for every finite J and all levels, with a uniform CA=2, since (zL)^delta(1+L/z)>=1 whenever the left side is nonzero. The finite level filter either keeps the single label or is empty. This works at both cusps and both signs.

Now set N=Q=T, omega=0, J={T+1,...,2T}, levels={T+1,...,2T}. The original threshold is T. For every one of the T levels, the inner coherent sum is sqrt(T), so the original levelEnergy equals T^(2+tau0). The S07 right side would be CJ*(QN)^delta*N*(N+Q)=2*CJ*T^(2+2*delta). This forces CJ>=T^(7/32-2*delta)/2, unbounded along dyadic T. No uniform CJ exists.

Thus even fixed estimates at both cusps and both signs plus the precise gap are not sufficient as abstract hypotheses to derive the original averaged field. This does NOT refute S07 for actual automorphic coefficients, nor show that no other use of the full manuscript hypotheses could supply it. It demonstrates why a wrapper that uses only the fixed bound, gap, and summation over levels cannot supply the missing field without a new power loss. At N=Q the full Theorem A threshold max(1,z/N,z^2/N^3) is bounded, so its larger fixed-level range does not remove this obstruction.

## Terminal delta
- Active root: S1 b=3/4, original F041/F043 -> hUpper.
- Real consumer: f041RestrictedMedium_of_classical_spectral_inputs.
- Before/after: original same-family trace and classical inputs remain open, including S06/S07.
- Reuse: original threshold, gap and consumer; source Theorem J remains the appropriate registered external input. Do not expand its proof body.
- New result: rigorous abstract diagnostic of non-implication; zero newly accepted necessary proof ancestors and zero finite certificate coverage.
- No Lean source change, build, kernel replay, new axiom, F041/F043/S1 closure, or change to other branches. Source-level diagnostic only.
- Stop signal: do not attempt S07 from S06+gap by summing independent fixed-level estimates. The next indispensable action is actual same-family application of the registered Theorem J (and A) or a genuinely sufficient original manuscript supplier.
