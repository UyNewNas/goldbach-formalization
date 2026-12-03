# F041: uniform subpower bound for the actual coprime packet index count

Baseline: `731c8571a22844cc86a66f16c7e73ea0c2d8b6f4`. Branch: `codex/line-b-m001-actual-s1-20261201`.
Phase I shared F041, frozen 1106 analytic appendix, ana:packet-coefficient
and ana:spectral-polynomial. Direct consumer: the explicit card(E) factor
in f041ActualBeta_signedPoissonBlock_return_of_fullCusp_packet_estimates.

Root: `ImbalancedChen.Part3.M001.f041ActualCoprimePacketIndices_subpower`.

For any M >= 1 and epsilon > 0, a uniform K > 0 is chosen before all
moving actual atoms, labels, and lengths. If x >= 1, the residue A is
nonzero, A <= x^M, and 2Y <= x^M, the original actual packet carrier
has card(E) <= K*x^epsilon. Every member divides a nonzero actual
signed beta key with absolute value < 2Y and prime support in A.
Choose a fixed natural r > 2M/epsilon; use Nat.floorRoot r n and
n/(Nat.floorRoot r n)^r. The latter divides A^r since every prime
exponent is the remainder modulo r, and the former is <= x^(M/r).
The pair is injective by the exact divisor identity. Apply the existing
divisor_pow_subpower to A^r with exponent epsilon/(2*M*r); the
two factors each cost at most x^(epsilon/2), up to one uniform
constant. This is an actual index-set estimate, not an invented
spectral estimate or a replacement carrier.

Reuse: f041SignedDyadicBetaCarrier, f041CoprimePacketIndices,
divisor_pow_subpower, Mathlib Nat.floorRoot and factorization identities.
No new assumptions beyond the stated physical length caps. The
physical application must still supply 2Y <= x^M (for the nonzero
active block; all-zero coefficients contribute nothing), and combine
this uniform payment with the actual per-packet spectrum and the
existing Fourier return. No claim that the full F041 or F043 or
hUpper is closed. No new external theorem proof, axioms, or placeholders.

Verification: pinned Lean 4.33.0-rc1, Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. P2 targeted strict
compilation, named axiom audit and independent leanchecker replay,
task cf73583f2a18434b9125092e348d46dc, exit 0,
60.74002369699883 s, peak RSS 6628491264 bytes.
Commands (existing LEAN_PATH overlay):
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4PacketCardSubpower.olean ImbalancedChen/P3BM001ActualSquareE2W4PacketCardSubpower.lean
lean -j1 -DwarningAsError=true Audit.lean
leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4PacketCardSubpower
```
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA-256:
`b0969b02535060a707b601b1367c02230f7da0425fa03eeff8eb3da4547a44c7`.
First attempt (7b2d362f1a004f87a9f01cab65052a9d) found two
arithmetic elaboration errors: explicit 1 <= A.factorization q,
and a redundant rpow rewrite. Both corrected without widening
the statement; unnecessary imports were removed. No full CI/root
dependency audit was run.
