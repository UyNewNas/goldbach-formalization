# F041: actual exceptional packet return from separate ABL and fixed-level A inputs

Baseline: `97407b4111c67b9d284a632461c88f3637bae96d`. Branch: `codex/line-b-m001-actual-s1-20261201`.
Phase I shared original F041, frozen ana:packet-coefficient,
ana:exceptional-fixed and ana:spectral-polynomial.

Root: `ImbalancedChen.Part3.M001.f041ActualExceptional_packet_return_of_ABL_A`.
Direct consumers/reuse: f041ActualBeta_signedPacketNormalization and
f041ActualExceptional_packet_return. The previous combined fixed-level
hFixed premise is discharged, not assumed. The actual signed beta
carrier, quotient and level fibre are used without changing coefficients,
the common m phase, or the spectral polynomial.

External source: Assing--Blomer--Li, Uniform Titchmarsh divisor
problems, arXiv:2005.13915v1, section 3.2, (3.3), Lemmas 3.1--3.2
and the exceptional reduction before (3.9):
https://arxiv.org/html/2005.13915v1#S3.SS2
The specialization is Q=z, q=1, r=z, s=1 and marked integer M=|a|*nu.
The existing actual signed packet theorem verifies (M,z)=1 and
(n,M)=1 on the support. Hence K_d=1 and the smooth-factor
decomposition for the marked multiplier M has only the coprime
packet. The weighted quadratic comparison from the cited reduction
is an explicit input on a compatible full spectral family at each level;
it is not claimed for arbitrary subsets of an oldform packet.
No common Hecke eigenvalue is assumed. Its loss constant KABL includes
the appropriate source subpower factors. No proof of an external
spectral theorem is introduced.

The second input is the cited Pascadi Theorem A (frozen
ana:exceptional-fixed), on the reduced signed coefficient at
Lc=ceil(L)-1/2, L=Y/nu, with threshold max(1,z/Lc). This module
proves injectivity of the natural quotient index at each fixed level
and sign, the precise marked-row sum identity, the reduced coefficient
mass equality and the classical interval support (Lc,2Lc].
On a nonempty fibre L>=1/2, 1/2<=Lc<=2L,
X0=1+Z/L<=3*max(1,z/Lc), and 1+Lc/z<=2*(1+L/Z).
The exponent cap and positive quadratic form give the original
hFixed with KN=6*KABL*KA. Empty fibres are handled exactly.
The cited input must be available at the corrected classical
endpoint length, including Lc=1/2; the arithmetic proof does not
establish the analytic endpoint theorem. All input constants remain
explicit. The already proved exceptional return is then invoked.

Remaining: actual complete spectral-family, transform and ABL/A/J
input instantiation, uniform source subpower constants and loss
absorption, regular discrete components and continuous marked
transport, geometric trace identity, packet/Fourier aggregate and
complete (24). No F041/F043/hUpper or terminal formula closure.
No whole-DAG rebuild, no new axioms or placeholders.

Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Strict compilation, named root axiom audit and independent target
leanchecker: task e3ff29b1184e456291e2acb2d21c726c, exit 0,
48.873714716 s total, peak RSS 6694727680 bytes.
Commands:
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4ExceptionalABL.olean ImbalancedChen/P3BM001ActualSquareE2W4ExceptionalABL.lean
leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4ExceptionalABL
```
Root axioms: propext, Classical.choice, Quot.sound.
Initial elaboration errors in singleton fibre inference and division
reassociation were corrected, followed by removal of an unused tactic.
Pinned compiled imports reused. No existing declaration changed.
Source Git blob: 28c3151a7c7c35b5331b5770b2b72d800c399218.
Source SHA256: ab13a945f2749be36f42a0758cdffaf51c79207bd89987c7f66f8532e1f8193c.
Object SHA256: 10e39134d275fde104a8d44ad6fc480c5b269ea36af27bc216ed9088bfbcd160.
