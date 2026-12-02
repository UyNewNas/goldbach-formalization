# F041: actual rectangular diagonal, beta norms, and the Poisson kernel

This checkpoint continues calibrated mainline B on
`codex/line-b-m001-actual-s1-20261201`, with parent
`ce41e7e9851e421fa41462e9483e19a39d2abdcf`.

**New closed locked F roots: 0. F041, F043, and actual hUpper remain OPEN.**
The new results discharge necessary actual-source premises of F041. They
do not prove the analytic spectral bound or the final restricted-medium
estimate.

## Frozen target and actual consumer

The calibrated lock is `short@e139be53476233d7e0c41ca452fbce04f9b2045c`,
`docs/FORMULA_LOCK_1106.md`, blob
`ede7cb601ddd34ef54df660cf9fac2aaf4dcd375`.
The manuscript is `UyNewNas/chen-imbalanced-semiprimes`, commit
`b09e5791235ea2249ebc100db9d728251b276efa`, frozen 2026-11-06.
F041 is `eq:current-medium-conclusion`:

\[
\sum_{q_1,q_2,q_3}\gamma_1(q_1)\gamma_2(q_2)\gamma_3(q_3)
\Delta_{q_1q_2q_3}=O_A\bigl(x(\log x)^{-A}\bigr).
\]

The original coprime mean, physical moduli, all four medium range gates,
the same auxiliary-SW family, and the order of uniform quantifiers remain
unchanged. The root is `RestrictedMediumTarget`; the nearest already
implemented actual consumer is
`exists_fixedCutoff_cauchy_E2_of_uniformAuxiliarySW`. Its missing input is
a sufficiently strong uniform bound for its literal `actualSquareE2`,
at the same `sep` and `T=U/(log x)^sep`.

The detailed root and hUpper audit is in `terminal_audit.md`. It is a
source/type/proof-body review of existing consumers, not a new compilation
claim for those consumers.

## 1. Actual rectangular diagonal normalization

Write `R1=2^u1.2`, `S1=2^u1.1`, `R2=2^u2.2`, `S2=2^u2.1`, and
`H=actualSquareE2Cutoff a j k`. On an original occupied Lambda, an actual
nonzero independent-owner W2 slice, and an occupied rectangular W4 block,
`f041ActualW4Diagonal_rectangular_normalized` proves

\[
\frac{U^2}{Q_1^2R_1R_2S_1^2S_2}
 \|\operatorname{actualW4Diagonal}\|
 \le Kx^\epsilon\left(\frac{U^2}{Q_1}\right)^2D_0(R_1,S_1),
\qquad D_0(R,S)=\frac{U^2R^2S}{x}.
\]

It reuses the literal diagonal multiplicity bound and the actual cutoff
substitution, each with epsilon/2. The physical lengths are
`B <= 4*U*R1`, `C <= 8*U*R2*S2`, and `F <= 4*U/Q1`.
The constant 128 is retained before the final uniform constant. The
second-side product `R2*S2` cancels exactly. No same-owner premise or
unpaid comparison factor is introduced.

The same module derives the original dyadic index bounds from nonzero
Lambda and proves the shared polynomial caps with exponent 32. These
caps are consumed by both quantitative results in this checkpoint.

## 2. Literal beta norm insertion, every positive nu

`f041W2RoughSlice_cutoff_ratio_lt_one` proves `H/S1 < 1` uniformly for
the actual slice at large x. It combines the accepted cutoff substitution,
the actual rough support caps, and the original medium range gates:

\[
H/S_1\le x^\sigma(Q_1/U)D_0(R_1,S_1)
\le8x^{-8\sigma}<1.
\]

`f041ActualBeta_rectangular_normInsertion` then proves, for every `nu>0`,

\[
\operatorname{f041ActualBetaL2}(\nu)
\le Kx^\epsilon(HS_1)^2F/\nu.
\]

This is the existing literal sum of squared beta norms, with the same
atom, actual endpoints, independent owners, common Fourier frequency,
smooth label and W4 block. The proof consumes
`f041ActualBetaL2_subpower` and removes its `1+H/S1` factor using the
proved ratio. The case `H<1` uses the accepted exact-zero theorem;
the caller is not required to assume `H>=1`.
Constants and thresholds precede all moving atoms and labels. The
total packet case `nu=1` and every positive divisor packet are retained.

## 3. Exact actual-beta Poisson identity

`f041BetaKernel_eq_poisson` identifies the original reciprocal kernel,
with the fixed `dyadicCutoff`, with its complete integer-frequency
Kloosterman series. In mathematical notation its right side is

\[
\sum_{c\in\operatorname{carrier}(C)}\mathbf1_{(z,c)=1}\psi(c/C)
 \frac Dc\sum_{m\in\mathbb Z}\widehat\psi(mD/c)
 S(m\overline z,\mathfrak a y;c).
\]

The original b/c carriers and unit masks are retained. The proof checks
the fixed bump's full support `[D/2,5D/2]`, matching the existing majorant
carrier exactly, and reuses `Physical.finiteKernel_poisson`.
It retains the positive linear-frequency sign, the inverse of z, the
factor D/c, and all integer m, including zero.

`f041W4SmoothBlock_eq_diagonal_add_poissonOffDiagonal` consumes the
identity in the actual W4 expansion. Its off-diagonal condition is the
nonzero determinant/coefficient coordinate y, not an assertion that
the Poisson frequency m is nonzero. The diagonal is retained separately;
both signs of y and the complete m series remain.

The W4 cutoff is a freely chosen nonnegative majorant in the already
proved second-Cauchy consumer. Existing `dyadicCutoff_nonneg` and
`dyadicCutoff_eq_one` supply its required bounds on `[1,2]`. This choice
does not require identifying it with a separately named outer E2
profile. The later separated Bessel/profile derivative estimates remain
part of the unproved spectral application.

## Terminal delta

| Field | Evidence and status |
|---|---|
| Goal | Frozen F041 restricted-medium estimate, uniformly for every precision A |
| Real consumer | Actual W4 reached by `f041W2RoughSlice_le_smoothW4`; ultimately `exists_fixedCutoff_cauchy_E2_of_uniformAuxiliarySW` and `RestrictedMediumTarget` |
| Missing premises before | Rectangular actual diagonal normalization; actual beta norm insertion; literal kernel-to-Poisson instantiation; actual common-block spectral bound and its global E2 return |
| Reused accepted suppliers | Literal diagonal/beta subpower bounds, actual owned cutoff substitution, actual W4 expansion, physical finite-kernel Poisson, and the existing original Cauchy/tail/correction suppliers |
| Verified necessary progress | The first three actual-source obligations above, with original arithmetic data and uniform quantifiers preserved |
| New certified finite coverage | 0; this is symbolic proof work, not a new finite numerical certificate |
| Missing premises after | Actual common-block Kuznetsov/regular/exceptional spectral estimate; rectangular spectral normalization and global E2 return with the consumer's same sep; final assembly into signedError |
| Root closed? | No. New closed F roots: 0 |
| Next indispensable action | Establish the actual `ana:spectral-polynomial` estimate from the precise permitted spectral inputs, with the same m interval at every level, then consume the existing Eq24-to-Eq25 algebra |

The already implemented SW principal variance, E1 payment, global smooth
tail and original exact-product corrections are not reopened. The
source review found no actual Kloosterman-to-spectral norm supplier
in the inspected project modules. `SpectralReturn25` explicitly supplies
scalar algebra, not that missing analytic estimate. No free `hSpectral`
assumption or new external axiom is inserted to conceal the gap.

## Verification and acceptance scope

`verification.json` records final source/object hashes, target axiom
outputs, exact successful jobs and commands. Each added module was
compiled in pinned Lean 4.33.0-rc1 and checked with
`leanchecker --verbose ImbalancedChen.MODULE`. The eight public target
axiom checks use only `propext`, `choice` and `Quot.sound`.

`owned_norm_review.md` is the independent read-only norm-insertion
review; `source_review.md` records the other source correspondence
checks. `spectral_supplier_audit.md` records the hard analytic frontier.
The adjacent logs preserve actual compiler/checker output.

This is focused compilation and new-module kernel replay relative to
the pinned imported environment. It is not a full clean Lake build or
a fresh replay of every imported module. Compilation of these necessary
ancestors does not close F041.
