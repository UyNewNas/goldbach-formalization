# Actual F041 amplitude separation and coprime packet mass

## Status and fixed scope

This is a **paper proof of a necessary manuscript deduction**, together with an
exact proposed Lean target. It is not a new compiled theorem, a Kuznetsov
implementation, or a proof of `ana:spectral-polynomial`. No compilation, kernel
audit, Git write, or change to an existing module was performed by this child.

Active formalization head:
`a87d67baf3f2c95b548695870e027da820a7a02f`, branch
`codex/line-b-m001-actual-s1-20261201`. Active goal is S1, `b = 3/4`, under
Goldbach Fast Formalization 0.1.5; the present F041 deduction is shared with the
frozen goal. The K1/K*/K0 correction does not change this deduction.

Frozen manuscript:
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/analytic-appendix.tex`, blob
`7cf3bbb16cd8924565eb439e474e0674f04631da`. Relevant locations are
`ana:off-diagonal-kernel`, `ana:kernel`, the paragraph immediately preceding
`ana:packet-coefficient`, `ana:spectral-polynomial`, and the normalization in
Appendix `app:classical`.

The actual starting point is
`ImbalancedChen.Part3.M001.f041BetaKernel_eq_poisson`, and its consumer is
`f041W4SmoothBlock_eq_diagonal_add_poissonOffDiagonal`, in
`P3BM001ActualSquareE2W4BetaPoisson.lean`. They use the actual
`f041ActualBeta` and
`OriginalSmoothPoissonTail.frequency`, whose factor is exactly

\[
 \frac Dc\widehat\psi(mD/c)
 S(m\overline z,\mathfrak a y;c).
\]

Here `psi` is the **existing actual project function**
`CommonSmoothCutoff.dyadicCutoff`; its Fourier transform is the existing
`𝓕 dyadicCutoffSchwartz`. Its plateau is `[1,2]` and its exact support is
contained in `[1/2,5/2]`. No equality is asserted between this Mathlib bump and
the separate explicit smooth construction printed near the beginning of the
manuscript. Applicability of the manuscript's permissible cutoff class to this
existing project choice remains a separate source-identification check.

## 1. Fix the actual signed block before separation

Write `A = |a| > 0`, `D = 2^p.1`, and `C = 2^p.2.1` for an actual W4 block.
Restrict the actual finite beta image to a dyadic block

\[
 Y\le u<2Y,\qquad Z\le z<2Z,
 \qquad (a,z)=1,
\]

and fix the sign `epsilon` of its original nonzero first coordinate:

\[
 b_\epsilon(u,z)
 :=\mathbf 1_{Y\le u<2Y,\,Z\le z<2Z,\,(a,z)=1}
   \,\mathrm{f041ActualBeta}(\epsilon u,z),\quad u,z\in\mathbb N_{>0}.
\]

The parameters of `f041ActualBeta` are the original
`a k S i y p₁ t H p`. The use of `t` there denotes its already fixed earlier
Fourier index; it is not a spectral height or the normalized Bessel variable
below. No replacement coefficient is introduced.

Let `I` be one actual common positive Poisson block, a subset of `[P,2P)`.
For the existing `CommonIntervalFourier.commonBlock J j`, take `P=2^j`.
Its endpoint convention is already matched to Pascadi's printed interval by
`mem_fullBlock_iff_classical_interval`, with `V=P-1/2 >= 1/2`.
In particular `I`, `P`, and the clipping integer `J` are fixed before `z`.

For a negative original frequency, set `m_original = sigma m`, `m>0`.
The actual complete Kloosterman definition satisfies the elementary identity

\[
 S(\sigma m\overline z,a\epsilon u;c)
 = S(m\overline z,\sigma\epsilon a u;c),\qquad \sigma\in\{1,-1\}.
\]

For `sigma=-1` this follows from the bijection `x -> -x` of the units modulo
`c`, under which both the linear and inverse terms change sign. Thus put
`a'=sigma epsilon a`; its absolute value and prime divisors are those of `a`.
Only the **actual Fourier transform argument** keeps the sign `sigma`.
This prevents taking a real square root of a negative `a*m*u` in a purported
uniform treatment of signed blocks.

After removing the outside Poisson factor `D/C`, the actual block is

\[
 \Lambda_{\sigma,\epsilon,I}
 =\sum_{u,z} b_\epsilon(u,z)
   \sum_{m\in I}\sum_{\substack{c\ge1\\(c,z)=1}}
   \frac Cc\,\psi(c/C)\widehat\psi(\sigma mD/c)
   S(m\overline z,a'u;c).                                      \tag{1}
\]

The original finite `smoothMajorantCarrier C` can first be replaced by all
positive `c`: the actual `psi(c/C)` vanishes outside that carrier. This order
of operations is essential; see Section 5.

## 2. The exact amplitude in the Kuznetsov normalization

Define positive normalized variables

\[
 v=m/P,\quad w=u/Y,\quad\zeta=z/Z,\quad r=PD/C,
\]

\[
 Y_0=\frac{4\pi\sqrt{APY}}{C\sqrt Z},\quad
 \xi=\frac{4\pi\sqrt{Amu}}{c\sqrt z},\quad
 \eta=\xi/Y_0.
\]

Then, as exact identities,

\[
 \eta=\frac{\sqrt{vw/\zeta}}{c/C},\qquad
 \frac cC=\frac{\sqrt{vw/\zeta}}\eta,
 \qquad \frac{mD}{c}=r\eta\sqrt{v\zeta/w}.                    \tag{2}
\]

The reciprocal prefactor must be retained. In the standard cusp denominator
`c sqrt(z)`, it has the following exact normalization:

\[
 \frac Cc\psi(c/C)\widehat\psi(\sigma mD/c)
 =\frac{C\sqrt Z}{c\sqrt z}\,
   \sqrt\zeta\,
   \psi\!\left(\frac{\sqrt{vw/\zeta}}\eta\right)
   \widehat\psi\!\left(\sigma r\eta\sqrt{v\zeta/w}\right).
                                                                  \tag{3}
\]

Consequently the outside factor is **`C sqrt(Z)`** and the normalized
amplitude contains **`sqrt(zeta)`**. Dropping `C/c`, or keeping it in addition
to the full factor in (3), gives the wrong spectral scale.

For three-variable Fourier expansion use the following concrete smooth
amplitude, extended by zero when any of `v,w,zeta,eta` is nonpositive:

\[
 G_{\sigma,r}(v,w,\zeta,\eta)
 =\psi(v)\psi(w)\psi(\zeta)\sqrt\zeta\,
  \psi\!\left(\frac{\sqrt{vw/\zeta}}\eta\right)
  \widehat\psi\!\left(\sigma r\eta\sqrt{v\zeta/w}\right).
                                                               \tag{4}
\]

On the actual block, the first three cutoff factors equal one. They are
fixed localizing factors for an exact identity, not a new arithmetic weight.
The amplitude no longer depends on `a`; `Y0` carries that dependence.

## 3. Fixed compact support and uniform derivatives in r

The first three cutoff factors restrict the variables to `[1/2,5/2]^3`.
Write `q=sqrt(vw/zeta)`. On this box

\[
 \frac1{\sqrt {10}}\le q\le\frac5{\sqrt2}.
\]

Whenever the inner cutoff is nonzero, `1/2 <= q/eta <= 5/2`, so

\[
 \frac2{5\sqrt {10}}\le\eta\le5\sqrt2.
\]

This is contained in `[1/10,8]`. The same closed support inclusion holds
for every derivative: differentiation cannot enlarge the support of a smooth
function. Thus (4) has a smooth extension by zero across every positive
coordinate boundary, and

\[
 \operatorname{supp}G_{\sigma,r}
 \subset [1/2,5/2]^3\times[1/10,8],                         \tag{5}
\]

independently of `r>=0`, `sigma`, and all physical scales. In particular
there are no singularities from the square roots or division by `eta` on
the support.

Here is the needed derivative assertion, including the dependence omitted
by an informal appeal to smoothness. For every multi-index `alpha` in
`v,w,zeta`, every `q>=0`, and every `N>=0`, there is a constant depending
only on these orders and on the fixed actual cutoff such that

\[
 \sup_{v,w,\zeta,\eta}
 |\partial_{v,w,\zeta}^{\alpha}\partial_\eta^q
      G_{\sigma,r}(v,w,\zeta,\eta)|
 \le C_{\alpha,q,N}(1+r)^{-N}.                             \tag{6}
\]

**Proof.** The fixed cutoff and all of its derivatives have bounded size
on a compact set. Differentiating the Fourier-transform factor by the chain
rule yields a finite sum of terms of the form

\[
 r^d\widehat\psi^{(d)}(\sigma r h(v,w,\zeta,\eta))
 \times\text{a bounded smooth factor},\qquad
 h=\eta\sqrt{v\zeta/w}.
\]

On the common compact support, `h` is bounded above and bounded below by
a positive absolute constant. The actual `widehat(psi)` is Schwartz, so
each derivative obeys a bound
`|widehat(psi)^(d)(s)| <= C_(d,M)(1+|s|)^(-M)` for every `M`.
Choose `M=N+d`. For `r<=1`, the displayed term is uniformly bounded.
For `r>=1`, `r^d(1+r h)^(-N-d) <= C r^(-N)`.
There are finitely many product/chain-rule terms. Their sum proves (6).
The same argument handles the derivatives of the inner cutoff, since their
supports remain in the same compact set. This proves uniformity for **all**
`r>=0`; it does not freeze `r`, presume `r<=1`, or charge an unspecified
power of the truncation length.

Only finitely many orders in (6) are needed by the registered Bessel
test-function input. This is an elementary deduction for the actual
`𝓕 dyadicCutoffSchwartz`, not a new automorphic input.

## 4. Actual Fourier separation and coefficient summability

Periodize (4) in its first three variables with period 4. It vanishes near
the boundary of `[0,4]^3`, so this is a smooth periodic function. For
`k=(k1,k2,k3) in Z^3` define its actual coefficient function

\[
 a_k(\eta;r,\sigma)
 =4^{-3}\int_{[0,4]^3}G_{\sigma,r}(v,w,\zeta,\eta)
    e(-(k_1v+k_2w+k_3\zeta)/4)\,dv\,dw\,d\zeta.             \tag{7}
\]

It is supported on `[1/10,8]`. Repeated integration by parts with
`1-Delta_(v,w,zeta)` gives, for every `M,q,N`,

\[
 \sup_\eta |\partial_\eta^q a_k(\eta;r,\sigma)|
 \le C_{M,q,N}(1+r)^{-N}(1+|k|^2)^{-M}.                   \tag{8}
\]

There are no boundary terms, and differentiating under the fixed compact
integral is justified by the uniform bounds just proved. The exact
Laplacian multiplier is `1+(pi^2/4)|k|^2`, comparable to `1+|k|^2` by
absolute constants. Thus (8) controls the derivative orders needed by the
Bessel input as well as the Fourier coefficient norm.

For any integer `M>=2`, set `w_k=(1+|k|^2)^(-M)` and

\[
 \Phi_k(\xi)=w_k^{-1}a_k(\xi/Y_0;r,\sigma).
\]

The series `sum_k w_k` converges: the sup-norm shell of radius `j>=1`
contains `24j^2+2` integer triples, and the summand is `O(j^(-2M))`.
Moreover, for each fixed required Bessel derivative order `q`,

\[
 \sup_{\xi>0}|\xi^q\Phi_k^{(q)}(\xi)|
 =\sup_{\eta>0}|\eta^q w_k^{-1}a_k^{(q)}(\eta)|
 \le C_{M,q,N}(1+r)^{-N}.                                \tag{9}
\]

The support is `[Y0/10,8Y0]`; after scaling by `Y0`, it is a fixed compact
positive interval. If the registered classical theorem is stated only for a
narrower fixed support, a **fixed finite smooth partition** of this compact
interval supplies the corresponding tests. Its number and derivative cost
are absolute; it does not partition the `m` interval differently at different
levels. The exact derivative order and printed support of that classical
theorem must still be checked at the source-application gate.

Absolute summability of (8) yields uniform convergence of the Fourier
series and of the finitely many required derivatives. Ordinary smooth
Fourier inversion therefore gives, on the actual block,

\[
 \sqrt\zeta\psi(c/C)\widehat\psi(\sigma mD/c)
 =\sum_{k\in\mathbb Z^3}w_k\Phi_k(\xi)
      e(k_1m/(4P))e(k_2u/(4Y)+k_3z/(4Z)).                 \tag{10}
\]

In particular, the `m` functional is exactly

\[
 \mathbf1_I(m)e(m\omega_k),\qquad \omega_k=k_1/(4P),      \tag{11}
\]

with the **same** `I` and `omega_k` at every `z`. No spectral-height
dependence has entered the other coefficient.

## 5. Exact separated ordinary Kloosterman block

Put

\[
 b_{\epsilon,k}(u,z)
   =b_\epsilon(u,z)e(k_2u/(4Y)+k_3z/(4Z)),
\]

and define the actual separated ordinary block

\[
 T_k=\sum_{u,z}b_{\epsilon,k}(u,z)
   \sum_{m\in I}e(m\omega_k)
   \sum_{\substack{c\ge1\\(c,z)=1}}
    \frac{S(m\overline z,a'u;c)}{c\sqrt z}\,
    \Phi_k\!\left(\frac{4\pi\sqrt{Amu}}{c\sqrt z}\right).
\]

Equations (3) and (10) give the exact identity

\[
             \Lambda_{\sigma,\epsilon,I}
             = C\sqrt Z\sum_{k\in\mathbb Z^3}w_kT_k.     \tag{12}
\]

This is the manuscript's actual separation step, prior to the registered
cusp conversion and Kuznetsov formula. Define `L_(P,k)=C sqrt(Z) T_k` if
one wants a separated block with the normalization of `ana:spectral-polynomial`.
Then `Lambda=sum_k w_k L_(P,k)`. A uniform bound on those actual separated
blocks transfers by the finite `l1` norm of `w`; it is not posited here.

**Carrier issue.** An individual `Phi_k` does not retain the correlated
original cutoff `c/C in [1/2,5/2]`. Keeping that sharp carrier on each
separated term would prevent application of the stated Kuznetsov identity.
Instead extend the original sum using `psi` support before expanding.
For actual `v,w,zeta in [1,2]`, `sqrt(vw/zeta)<=2`, and support (5) then
forces `c/C<=20` for every nonzero separated term. Thus all separated
`c` sums are still finite, uniformly restricted to `1<=c<=20C`.
The Fourier series cancels to zero outside the original carrier only after
summation over `k`. This gives a direct justification of every sum exchange
in (12) using finitely many actual `u,z,m,c` and an absolutely convergent
Fourier series. No convergence assertion for an arbitrary spectral measure
is needed for (12).

## 6. The exact packet coefficient and squared-mass partition

Apply only the manuscript-registered cusp conversion and packet operation
to `T_k`. The former contributes `e(-a' u/z)` to the ordinary coefficient.
The latter, for `u=nu n`, contributes
`e(n(a'nu-1)/z)` and leaves the `m` functional unchanged. Their phases
multiply to `e(-n/z)`. Hence the actual transformed coefficient is

\[
 b_{\epsilon,k,\nu}(n,z)
  =\mathbf1_{(n,A)=1}\,b_\epsilon(\nu n,z)
   e(k_2\nu n/(4Y)+k_3z/(4Z))e(-n/z),\qquad \nu\mid A^\infty.
                                                               \tag{13}
\]

This dictionary is a **conditional application of the registered classical
identity**, not a proof of that external identity. The purely arithmetic
and norm claims below do not depend on it.

In particular, after the exact signed-frequency reduction, `a'` can be
negative. The original classical input must be checked in that sign
convention: the formula must either explicitly cover the negative index or
derive it using the basis's parity normalization. No value of a negative
Hecke index is defined here by notation. A proved unit parity factor may
remain on the corresponding spectral component without changing its norm;
the opposite-sign branch has no holomorphic contribution. The phase algebra
`e(-a'nu n/z)e(n(a'nu-1)/z)=e(-n/z)` is exact in either sign, but does not
by itself supply the required Fourier-coefficient identity.

Define the actual squared masses

\[
 C_\nu^2=\sum_{n,z}|b_{\epsilon,k,\nu}(n,z)|^2
        =\sum_{\substack{n,z\\(n,A)=1}}|b_\epsilon(\nu n,z)|^2,
 \qquad B^2=\sum_{u,z}|b_\epsilon(u,z)|^2.                  \tag{14}
\]

All phases in (13) are unit modulus, so `C_nu^2` is independent of `k`
and of the frequency sign. It is at most the manuscript's unrestricted
`B_nu^2=sum_(n,z)|b_epsilon(nu n,z)|^2`.

For each positive `u`, unique prime factorization gives a unique pair

\[
 u=\nu n,\quad \nu\mid A^\infty,\quad (n,A)=1,
 \qquad
 \nu=\prod_{p\mid A}p^{v_p(u)}.                          \tag{15}
\]

Indeed every prime dividing `A` must put its full valuation in `nu`, since
it cannot divide `n`; a prime not dividing `A` cannot divide `nu`.
Conversely the displayed product divides `u` and its complementary quotient
has no prime in common with `A`. This proves existence and uniqueness,
including `A=1`, when the empty product is 1.

The actual beta support is finite and `nu<=u<2Y`, so reindexing (14) by
the bijection (15) is a finite operation and gives

\[
                    \sum_{\nu\mid A^\infty}C_\nu^2=B^2.  \tag{16}
\]

This is an **exact actual coefficient identity**, not a generic bound by a
freely selected norm. In contrast, the corresponding equality with the
unrestricted `B_nu^2` is generally false: if `A=2` and the only nonzero
coefficient has `u=2`, it is counted both at `nu=1` and `nu=2` in that sum.
The coprime mask in (13) is indispensable if one wants the exact partition.

## 7. Why this exact partition is used by the second spectral term

This section checks the manuscript algebra after its registered spectral
norm bounds have actually been applied; it does **not** assert their
applicability or insert them as a proved Lean premise.

Write `L=Y/nu`, `X0=1+Z/L`, `X=1/Y0`, and `0<=theta<=1/2`. With the
actual masses retained, the squared exceptional contribution for one
packet is bounded by the product of:

\[
 \frac{C^2Z}{(1+Y_0)^2}(A\nu)^\theta,
 \qquad (1+L/Z)C_\nu^2,
 \qquad P(P+Z)\left[1+
   \left(\frac{P(1+X/\sqrt{X_0})^2}{(P+Z)^2}\right)^\theta\right].
\]

For the actual occupied positive blocks `P>=1`, the constant part of this
bracket is absorbed into the regular expression; use
`P/(P+Z)^2<=1` and `(1+s)^(2 theta)<=1+s^(2 theta)`.
The part with `X^(2 theta)` has the exact cancellation

\[
 (A\nu)^\theta(L+Z)(P+Z)
 \left(\frac{PX^2}{X_0(P+Z)^2}\right)^\theta
 =(16\pi^2)^{-\theta}(C^2Z)^\theta
      (L+Z)^{1-\theta}(P+Z)^{1-2\theta},                 \tag{17}
\]

because `Y0^2=16 pi^2 A P Y/(C^2Z)` and `nu L=Y`.
The central cancellation is already supplied algebraically by
`ImbalancedChen.Part3.ExceptionalWeightGeometry.packet_power_cancellation`,
with its full `16*pi^2` denominator. Reuse that declaration after identifying
the actual ratio; (17) does not call for a duplicate scalar Lean proof.
Since `nu>=1`, the remaining `L+Z` is bounded by `Y+Z` with the correct
nonnegative exponent. Now (16), and **not** an unjustified disjointness
claim for `B_nu^2`, supplies the required single `B^2` in

\[
 P_0(C^2Z)^\theta(Y+Z)^{1-\theta}(P+Z)^{1-2\theta}B^2,
 \qquad P_0=\frac{PC^2Z}{Z+T_0}.
\]

The comparison of `PC^2/(1+Y0)^2` with `P0` is by an absolute constant.
For the regular part one may instead use `C_nu^2<=B_nu^2` packet by
packet. This keeps the two roles of the masses distinct. Each symbol with
superscript 2 here is a squared mass; the existing `eq24Cost` takes a norm
parameter and squares it, so the squared mass must not be supplied as that
norm.

When combining packets in a norm, any weighted Cauchy/divisor loss must
still be paid within the manuscript's `x^epsilon`. The exact mass identity
does not assert that the number of smooth packets is uniformly constant.

## 8. Smallest nontrivial Lean target on the current actual definitions

The most immediate arithmetic target is the **actual coprime packet mass
partition**, whose necessity is (16) in the passage to the second term of
`ana:spectral-polynomial`. It does not require a spectral model or the
missing analytic estimate.

Use an actual finite dyadic/sign restriction `T` of
`(f041BetaImage a k S i y H p).filter (fun q => q.1 != 0)`. No new beta
function is needed. Put `A=a.residue.natAbs` and define the finite packet
index and fibres literally by

\[
 \mathcal V=\left\{\nu\in\bigcup_{q\in T}\operatorname{divisors}(|q_1|):
                  \ \forall\ell\in\operatorname{primeFactors}(\nu),
                              \ \ell\mid A\right\},
\]

\[
 T_\nu=\{q\in T:\nu\mid |q_1|,\ (|q_1|/\nu,A)=1\}.
\]

The exact intended theorem, with the existing beta arguments unchanged,
is

\[
 \sum_{\nu\in\mathcal V}\sum_{q\in T_\nu}
   \|\mathrm{f041ActualBeta}\ a\ k\ S\ i\ y\ p_1\ t\ H\ p\ q\|^2
 =\sum_{q\in T}
   \|\mathrm{f041ActualBeta}\ a\ k\ S\ i\ y\ p_1\ t\ H\ p\ q\|^2. \tag{18}
\]

Necessary hypotheses are `a.residue != 0` and the displayed actual support
inclusion of `T`; every fibre first coordinate is then nonzero. The proof
uses the existence-and-uniqueness in (15), finite sum interchange, and the
unique membership of each key. The signed key is handled by `natAbs` for
the packet index and the exact division `q.1 / (nu : Z)` for the transformed
coefficient. No free mass bound, Fourier estimate, or Eq24 hypothesis is
needed. The important arithmetic lemma to reuse or prove is the unique
smooth/coprime factorization, not a fresh generic finite-fibre API.

A Lean-friendly existence proof can avoid introducing valuation machinery:
take the largest divisor `nu` of the positive integer `u` whose every prime
factor divides `A`. This is a nonempty finite set since it contains 1. If
`n=u/nu` is not coprime to `A`, choose a common prime factor `ell` of `n`
and `A`. Then `nu*ell` is another qualifying divisor of `u`, but is
strictly larger, a contradiction. For uniqueness, from
`nu1*n1=nu2*n2`, smooth support of `nu1`, and `(n2,A)=1`, first deduce
`(nu1,n2)=1` by excluding a common prime. The divisibility
`nu1 | nu2*n2` then gives `nu1 | nu2`. Symmetry gives the reverse
divisibility, hence equality of the positive smooth parts and their
quotients. This uses only finite divisors/maximality, prime divisors of
products, and ordinary coprime divisibility cancellation. Reuse those
existing arithmetic suppliers if available; the displayed prime-factor
product in (15) is not required as a new API.

Reindexing a fibre by `(q.1/nu,q.2)` is injective because `nu>0` and
`nu` divides `q.1`. This yields the literal coefficient sum in (14);
unit-modulus simplification then supplies (16) for (13). These are the
necessary bridges; merely partitioning by a new arbitrary function and
omitting the arithmetic identification would not close this target.

Existing `f041ActualBeta_rectangular_normInsertion` remains the supplier
for the unrestricted squared-mass upper bounds. The current
`CommonIntervalFourier.commonBlock_completion` and
`commonBlock_weighted_energy_le_uniform_bound` remain the suppliers for
the common clipping cost **once the actual spectral array is supplied**.
They are not substitutes for constructing that array.

### Pinned source reuse checked in this review

A read-only source check at Mathlib commit
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` found the following exact public
declarations. These are source-verified candidates, not newly compiled or
axiom-audited applications in the actual target environment.

| Required part | Existing declaration |
|---|---|
| `nu | A^infinity` as prime-factor support | `Nat.exists_dvd_pow_iff` and `Nat.dvd_pow_self_iff` |
| Nonempty finite candidate set of divisors | `Nat.mem_divisors`, `Nat.one_mem_divisors`, `Nat.pos_of_mem_divisors` |
| Maximal qualifying divisor | `Finset.max'_mem`, `Finset.le_max'` |
| A common prime when the quotient is not coprime | `Nat.Prime.not_coprime_iff_dvd` |
| Divisibility cancellation for uniqueness | `Nat.Coprime.dvd_mul_right`, `Nat.Coprime.dvd_mul_left` |

The precise source paths, immutable blobs, and displayed types are recorded
in `packet_reuse_source_audit.md` in this directory. An initial lookup of the
old `Mathlib/Data/Nat/Divisors.lean` path returned 404; the actual pinned path
is `Mathlib/NumberTheory/Divisors.lean`. No project/dependency-wide search was
repeated.

### Self-review of hidden ranges and the classical-input boundary

- For any packet with `C_nu^2 != 0`, there is an integer `n>=1` with
  `n<2Y/nu`; hence `L=Y/nu>1/2`. Empty packets must be discarded before
  invoking a theorem requiring `L>=1/2`. No such theorem is needed for an
  empty packet.
- The actual positive common block has `P=2^j>=1`. The existing interval
  supplier uses the printed parameter `V=P-1/2`, for which
  `P/2<=V<=P` and `V>=1/2`. Its `V(V+Z)` cost is bounded by `P(P+Z)`.
  Moreover `V/(V+Z)^2` and `P/(P+Z)^2` are comparable by fixed absolute
  constants, so the continuation factor has the same form after this
  endpoint conversion. The original printed threshold is still checked
  in `V`; it must not be silently relabeled as an equality in `P`.
  The existing `ExceptionalWeightGeometry.classicalMScale_bounds` and
  `fullBlock_classical_support` already supply this endpoint comparison.
- If the classical level sum is printed on `(Z,2Z]`, the actual lower
  endpoint `z=Z` cannot simply be discarded. The existing
  `ExceptionalWeightGeometry.level_plateau_classical_cover` covers the
  actual closed plateau by `(Z/2,Z]` and `(Z,2Z]`.
  `classicalLevelScale_bounds` gives the needed scale comparison for the
  actual dyadic `Z>=1`. This is a fixed two-piece level decomposition; it
  leaves the same `I` and `omega_k` on both pieces and at every level.
- For the fixed-level exceptional input, the weight used on the n side is
  `1+X0=2+Z/L`, which is bounded by a fixed constant times
  `max(1,z/L)` because every actual `z` lies in `[Z,2Z)`. Its coefficients
  in (13) depend on `z` but not on the spectral height, as required by the
  frozen input record.
- The larger m-side weight is `(1+X/sqrt(X0))^2`; the spectral-exponent
  continuation is required when it is outside the original Theorem J
  range. Neither the construction nor (16) removes this requirement.
- Section 7 is conditional on the **actual exceptional Bessel transform
  bound as well as the two actual spectral norm bounds**. In particular
  its displayed `(1+Y0)^(-2)` prefactor must come from the appropriate
  registered transform estimate with its actual test seminorm. It is not
  inferred from the regular real-height bound, and this review does not
  assert that a new external estimate has been proved.
- The `x^epsilon` costs of packet combination, test transforms, divisor
  losses, and regular height summation remain separate analytic budget
  obligations. An infinite-height `T^epsilon` factor cannot be frozen.
- This review checked the frozen Appendix's stated external-input ranges.
  It did **not** independently re-read the original ABL/Pascadi/Drappeau
  papers. Their exact hypotheses, normalizations, negative-index treatment,
  and constants are still a source-application gate. Thus the new paper
  work closes no actual Kuznetsov/norm applicability premise by citation
  alone.

## 9. Remaining hard cut and admission verdict

The construction above resolves the paper-level ambiguity about the actual
amplitude, its uniform derivative control, the `C sqrt(Z)` normalization,
the common `m` phase, the expanded `c` carrier, and the exact coprime packet
mass identity. It identifies a genuine target for Lean, rather than an
arbitrary-measure shell wrapper. This child supplies no new `.lean` file
because no compiled statement or declaration reuse has been checked for the
proposed arithmetic target.

Still missing in the actual chain:

1. Lean realization of the actual separated representation (12), including
   the exact sign and support identities and Fourier inversion on the
   fixed box, or a genuine already-proved supplier of it.
2. Precise application of the manuscript-registered cusp/packet/Kuznetsov
   identities to these actual tests and coefficients, with the specified
   Maass, holomorphic, and continuous normalizations.
3. The registered regular and exceptional norm bounds on the resulting
   actual arrays; the regular shell sum must pay the `T^epsilon` growth,
   and partial-interval completion must use one phase on the whole level
   vector.
4. The actual Eq24 estimate, followed by the already available scalar
   `SpectralReturn25.eq24_to_eq25_on_occupied_commonPoissonBlock` and
   actual norm insertion in the true E2/distribution consumer.

No new automorphic theorem is proposed for formalization outside the
registered manuscript-input boundary. No `axiom`, `sorry`, `admit`,
`native_decide`, or `unsafe` is used or proposed.

### Terminal delta

| Field | Result |
|---|---|
| Active phase/root | S1 b=3/4; shared original F041 medium estimate |
| Goal | Actual amplitude/packet deduction necessary for `ana:spectral-polynomial` |
| Actual source consumer | Actual-beta Poisson block, then original Eq24/Eq25 and the actual E2 chain |
| Missing before | Actual separated representation; applicable classical spectral arrays and bounds |
| Reused accepted supplier | `f041BetaKernel_eq_poisson`; actual signed beta; actual Schwartz cutoff; actual squared-mass bound; common interval completion at its existing conditional scope |
| New paper deduction | Equations (3), (6), (10), (12), (13), (16), and cancellation (17), all on the actual coefficient/block |
| Newly compiled necessary ancestors | 0 |
| New finite coverage | 0 |
| Missing after | Above actual representation/application hard cut; (18) is now a precise independent candidate |
| New S1 roots closed | 0 |
| New frozen F roots closed | 0 |
| Next indispensable action | Reuse/prove actual packet partition (18) and formalize actual separation/application, keeping the true `m` functional and classical boundary |

