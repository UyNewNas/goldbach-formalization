# Phase I / F041: actual spectral polynomial and classical-input boundary

## Scope and evidence

- Active target: the separately authorized Phase I theorem at b=3/4. The
  original F041 formula and the 2026-11-06 target retain their meanings.
- Formalization source: `UyNewNas/goldbach-formalization`, branch
  `codex/line-b-m001-actual-s1-20261201`, commit
  `f63b9a65f0367cf8cd999dab720a8f8ba22c5611`.
- Frozen mathematical source: `UyNewNas/chen-imbalanced-semiprimes`,
  commit `b09e5791235ea2249ebc100db9d728251b276efa`,
  `paper/release-20261106/en/analytic-appendix.tex`, Git blob
  `7cf3bbb16cd8924565eb439e474e0674f04631da`.
- Read in full for this audit: the reciprocal-kernel spectral subsection,
  its regular/exceptional summation argument, the return to convolution
  scales, and `app:classical` at the end of that file.
- Status: **SOURCE_REVIEWED**. This round did not compile a new spectral
  theorem or replay existing spectral modules. The prior exact Poisson
  instance has its separate accepted compilation/replay receipt.
- External citations below are registered as the frozen manuscript's
  specified inputs and conditions. Their original publications were not
  independently revalidated in this round. No external theorem was
  formalized, assumed as a new axiom, or relabeled as a proved supplier.

## Exact hard target and current arithmetic source

For the actual signed determinant block y and level z, the accepted
`f041BetaKernel_eq_poisson` gives the complete physical series

\[
\sum_c 1_{(z,c)=1}\psi(c/C)\frac Dc
  \sum_{m\in\mathbb Z}\widehat\psi(mD/c)
  S(m\overline z,\mathfrak a y;c).
\]

Its actual-beta consumer is
`ImbalancedChen.Part3.M001.f041W4SmoothBlock_eq_diagonal_add_poissonOffDiagonal`.
The zero determinant has been separated; m=0 has not been deleted or
counted as a nonzero spectral block.

The missing nonzero-block conclusion is `ana:spectral-polynomial`:

\[
|\mathcal L_P|^2\ll x^\epsilon P_0\left\{
\sum_{\nu\mid\mathfrak a^\infty}(|\mathfrak a|\nu)^\theta
(Y/\nu+Z+T_0)(P+Z+T_0)B_\nu^2
+(C^2Z)^\theta(Y+Z)^{1-\theta}(P+Z)^{1-2\theta}B^2
\right\},
\]

\[
P_0=\frac{PC^4Z}{|\mathfrak a|PY+C^2Z},\qquad
T_0=\frac{|\mathfrak a|PY}{C^2},\qquad \theta=7/32.
\]

Here L_P must be the actual separated Kuznetsov block of the displayed
kernel; B and B_nu are norms of its actual coefficient array. They are
not arbitrary reals chosen to dominate a new object. In particular,
the accepted `f041ActualBeta_rectangular_normInsertion` is a bound for
**squared mass**; the existing `eq24Cost` parameter B_nu is a norm and is
squared in that definition.

The exact existing scalar consumer is
`ImbalancedChen.Part3.SpectralReturn25.eq24_to_eq25_on_occupied_commonPoissonBlock`
(and `eq24_to_eq25_seven_thirtyseconds`). It has no actual L_P or kernel
on its left side. It may be applied only after the displayed analytic
bound and its physical coefficient dictionary are supplied.

## Classical inputs actually prescribed by the manuscript

The source uses trivial character at level z, cusps infinity and 1,
and `(a,z)=1`. Its specified scaling matrices are
sigma_infinity=I and sigma_1=((sqrt z,0),(sqrt z,1/sqrt z)).

| Registered source | Precise role and conditions retained in the manuscript |
|---|---|
| Drappeau, Lemma 4.3 | Cusp conversion with the stated scaling matrices. The conversion introduces e(a*y/z); the ordinary Kloosterman coefficient therefore carries e(-a*y/z). The original coprimality and physical kernel must be matched. |
| ABL, Lemmas 3.1 and 3.2, and (3.3) | On each normalized oldform dilation, write y=nu*n, nu supported on the prime divisors of a, (n,a)=1. The displayed packet identity is R_v(a*nu*n)=lambda_v(a*nu)*e(n*(a*nu-1)/z)*R_v(n). Together with the cusp phase this leaves exactly e(-n/z). Frobenius packet cost is z^epsilon after divisor losses. |
| Kim--Sarnak | Together with packet Cauchy, supplies the factor (abs(a)*nu)^(7/64+epsilon); exceptional exponents satisfy tau_j=2*sqrt(1/4-lambda_j)<=7/32. No eigenvalue is declared common to different oldform dilations. |
| Pascadi, Proposition E | Fixes the regular spectral Fourier normalization and the positive measures used in the Kuznetsov identity. Same-sign and opposite-sign branches must use their actual transforms; the opposite-sign branch has no holomorphic term. |
| Drappeau, Proposition 4.7, and Pascadi, Lemma H | For T>=1, L>=1/2 and a coefficient sequence on n asymp L, the exact positive regular norm Q_(z,cusp)(T;b) is at most a uniform constant times (z*L*T)^epsilon*(T^2+L/z)*sum_n abs(b_n)^2. Both cusps are the ones fixed above. |
| Pascadi, Lemma D | Bessel transform estimates for the actual admissible test function. The manuscript uses the global bound (1+abs(log Y0))/(1+Y0), and decay abs(t)^(-5/2)+Y0*abs(t)^(-3) above max(1,2Y0). The required test-function derivatives must be established for the separated amplitude. |
| Pascadi, Theorem A | Fixed-level exceptional norm at cusp 1: weighted by X^tau_j, bounded by (z*L)^epsilon*(1+L/z)*sum abs(b_n)^2 for X bounded by a constant times max(1,z/L). Coefficients may depend on level but must be independent of spectral height. |
| Pascadi, Theorem J | Level-average exceptional m norm bounded by (Z*V)^epsilon*(Z+V)*V for X bounded by a constant times max(V,Z^2/V). The interval I subset (V,2V] and phase omega are the same at every level. The manuscript's finite Fourier completion pays a logarithmic squared loss for partial I. |
| ABL, Lemma 3.2; Young, Proposition 8.2 | Corresponding holomorphic and continuous quadratic forms and the continuous formal Plancherel interpretation. An Eisenstein coefficient is not treated as an individually square-integrable spectral vector. |

The regular positive norm has exactly these three components:

1. Maass atoms with measure weight 1/cosh(pi*t_j).
2. Holomorphic atoms with weight 1/(2*pi), after the specified factorial
   and Fourier coefficient normalization, and height k-1.
3. Continuous coefficients integrated with dt/pi, summed over cusps;
   there is no additional hyperbolic measure factor in this convention.

These weights cannot be changed by an abstract norm convention. The
manuscript applies Cauchy inside each component's own positive measure,
then combines components. Exceptional Maass weights are comparable to
unweighted ones by the specified imaginary-height bound 7/64.

## Manuscript deductions that remain between the inputs and Eq24

The source first normalizes

\[
Y_0=\frac{4\pi\sqrt{|\mathfrak a|PY}}{C\sqrt Z},\quad
v=m/P,\quad w=y/Y,\quad \zeta=z/Z,\quad
c/C=\sqrt{vw/\zeta}/t.
\]

The actual normalized amplitude must be separated on a fixed compact
box. This step must keep the C/c contribution after D/C is factored
out, the actual Fourier profile, and one common factor 1_I(m)e(m*omega)
at every spectral level. The coefficient norm is summable only after
choosing the Fourier decay order above the fixed Bessel derivative
order and budgeting its losses. No such actual separation theorem was
supplied by the modules examined here.

The regular part then uses a genuine shell estimate. With the actual
n-side and m-side coefficient arrays A(t), B(t), cumulative squared
norm bounds (T^2+u0)*A0^2 and (T^2+v0)*B0^2 imply

\[
\int |\mathcal H(t)A(t)B(t)|\,d\mu_z(t)
\ll\frac{1+|\log Y_0|}{1+Y_0}
\sqrt{(1+Y_0^2+u_0)(1+Y_0^2+v_0)}A_0B_0.
\]

On high dyadic shells the norm-product growth is quadratic and the
Bessel factors leave the summable powers 2^(-j/2) and 2^(-j). The
T^epsilon allowance in the registered large sieve must also be paid
in this convergence argument, by taking its exponent sufficiently
small. It cannot be declared uniformly constant over an unbounded
height variable. The subsequent level Cauchy and packet cost produce
the regular term of Eq24.

The exceptional part combines the actual fixed-level n norm at
X0=1+Z/L with the actual common-interval m norm at
(1+X/sqrt(X0))^2, X=1/Y0. The factor abs(a)*nu cancels only in the
appropriate product term after both norms and the squared packet
cost have been multiplied. The existing scalar geometry proves useful
power identities, but not the two actual spectral inequalities.

## Reuse search and admission decision

The locked recursive GitHub tree was queried with `truncated=false`.
A bounded filename inventory for spectral/Kuznetsov/cusp/packet/Bessel/
regular/large-sieve candidates returned, among relevant files:

- `ImbalancedChen/Part3ExceptionalWeightExtension.lean`, blob
  `3d187ff52e47eafebe9d74302a01f67948232c5c`;
- `ImbalancedChen/Part3ExceptionalWeightGeometry.lean`, blob
  `ffe0b0e4b2d1bb50b81cfaa64464e8a8f44d9dd0`;
- `ImbalancedChen/Part3SpectralReturn25.lean`, blob
  `6d2e75075ce6c2181f8f0a2b1f7bcdc22c683675`.

Their relevant statements and proof roles were re-inspected. Extension
and Geometry retain `full_uniform` for the same coefficient array and
an eigenvalue bound. Return25 supplies scalar algebra. The prior audit
also source-reviewed the exact physical Poisson and common Fourier
completion modules. This does not claim an exhaustive textual search
of every archived module; the parent has a separate lower-level reuse
audit of the underlying MathlibNt environment.

**Candidate-admission decision: no new spectral Lean wrapper admitted.**
At this frontier the desired full Lean statement needs the actual
separated block and its Maass/holomorphic/continuous coefficient and
measure dictionaries. Those actual objects/representation suppliers
were not found in the inspected chain. A theorem over an arbitrary
measure and arbitrary A/B arrays could prove the displayed shell
calculus, but would leave precisely the absent actual instantiation.
It is not accepted here as closure of the actual spectral polynomial.
Likewise assuming `norm actualBlock ^ 2 <= eq24Cost` would assume the
target, and is rejected.

The next admitted hard work must either reuse a genuine actual spectral
representation found by the lower-level search, or establish the
manuscript's precise actual representation/application interface to
the registered classical inputs. The registered external source names
alone do not instantiate it. A relaxed b does not discharge any of
these analytic premises without a separate proof about the actual
Phase I coefficient family.

## Terminal delta

| Field | Result |
|---|---|
| Active phase/root | Phase I b=3/4; original F041 remains a distinct frozen shared-source target |
| Goal | Actual common-frequency Kloosterman block satisfies ana:spectral-polynomial |
| Real downstream consumer | Eq24-to-Eq25 comparison, actual rectangular norm insertion, actual E2, then the original uniform Cauchy consumer |
| Missing before | Actual spectral representation/data and application of the registered regular/exceptional inputs; subsequent actual Eq24 bound |
| Reused accepted work | Exact actual-beta Poisson source and actual squared-mass bound; scalar return and conditional interval/geometry suppliers retain their previous scopes |
| This round's verified progress | Source-level identification of every classical input, exact norm measures, and the substantive missing manuscript deductions; no new compiled spectral theorem |
| New finite coverage | 0 |
| Missing after | Same actual spectral hard cut; no assumption was inserted to hide it |
| New Phase I root closures | 0 |
| New frozen F closures | 0 |
| Next indispensable action | Supply the actual separated spectral representation and applicable classical norm data, preserving the common m functional, then prove the regular/exceptional sum bound |

No compiler job was submitted for a new proof; no source belonging to
another agent was changed, and no repository commit was created by
this audit subtask.
