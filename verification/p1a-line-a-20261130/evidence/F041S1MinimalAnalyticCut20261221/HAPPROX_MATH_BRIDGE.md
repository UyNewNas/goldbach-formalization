# F041.M.complete: hApprox mathematical bridge, original norm and cusp frames

**Result:** hApprox follows mathematically from the registered classical $L^2$ spectral theorem on the identical level and measure, using the explicit classical definition/decomposition and the argument below. This is not a new spectral estimate, a numerical result, a Lean proof instance, or closure of F041. No compile, code, numeric replay, or GitHub write in this task.

## Exact external source and scope

1. S. Drappeau, [Sums of Kloosterman sums in arithmetic progressions, and the error term in the dispersion method](https://drappeau.perso.math.cnrs.fr/documents/divtm-siegel.pdf#page=12), §4.1.2, author PDF p.12, takes an orthonormal Maass cusp basis for the weight-zero Petersson product and the pure-point $L^2$ cusp spectral resolution. Its bibliography entry [Iwa02] is H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., GSM 53, AMS, 2002. The project already registers the classical Maass basis under F041.M.basis / ext01, ext03, ext04; this is a clarification of that same external input's exact domain, not a new hypothesis about an arbitrary space.
2. In [Iwaniec's exact authored text, second edition](https://www.scribd.com/document/909808834/Iwaniec-2002-Spectral-Methods-of-Automorphic-Forms), pp.56–58, (3.10) defines the incomplete Eisenstein seeds; Lemma 3.3 and (3.14) prove the zero-mode pairing for any absolutely integrable automorphic $f$, not only differentiable ones; (3.16) is the orthogonal split of the **whole** $L^2(\Gamma\backslash\mathbb H)$ into the norm-closed cusp and incomplete-Eisenstein spaces. Theorem 4.7, p.69, (4.15), supplies norm convergence of the expansion in any complete orthonormal cusp basis. Theorem 7.3, pp.102–103, identifies the incomplete-Eisenstein closure with residual $\oplus$ continuous spectrum. These are the explicit space definition and completion of the already quoted classical theory. Pascadi [§3.3 / Thm. J](https://arxiv.org/html/2404.04239v3#S3) belongs to later *same-family* inputs; it is not needed for this hApprox argument. No new conditions on that estimate, no new external bounds or spectral normalization, and no reproof of Iwaniec's spectral theorem.

## 1. Exact underlying L² space and all normalized frames

Take a positive integral level $N$. Work with the effective group $\overline\Gamma=\Gamma_0(N)/\{\pm I\}$, acting on $\mathbb H$ and with canonical measure $d\mu=dx\,dy/y^2$. The project uses exactly the pushforward of hyperbolic measure from the original carrier; its reduced carrier removes measure-zero boundaries. Source [Part3Gamma0QuotientConullTransport, L25–45](https://github.com/UyNewNas/goldbach-formalization/blob/006f54eb3e989d6c91cbad2a97131019a7056dfd/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3Gamma0QuotientConullTransport.lean#L25-L45), and the [actual conull-carrier receipt package](https://github.com/UyNewNas/goldbach-formalization/blob/006f54eb3e989d6c91cbad2a97131019a7056dfd/docs/source-only/20261129-p3b-pp-hdistribution/evidence/b38_f041_quotient_conull_carrier_20261202/README.md), give the exact pushforward equality, not just equivalent null sets. This is the classical weight-zero Petersson measure in Drappeau, with no extra 2, index, width, or volume normalization. Finite index in $\mathrm{SL}_2(\mathbb Z)$ implies finite covolume. An invariant pointwise measurable $f$ as in the binder descends measurably and the established measure-preserving map identifies the $L^2$ norm computed on the carrier and on $\overline\Gamma\backslash\mathbb H$. In particular $L^2\subset L^1$ on this quotient, by Cauchy–Schwarz with the constant $\mathbf1$. Do not construct a new globally surjective inverse.

Every cusp of this congruence group can be represented by $\mathfrak a=g\infty$, $g\in\mathrm{SL}_2(\mathbb Z)$: parabolic fixed points of integral matrices are rational or infinity; every such point is a cusp because a positive power of $gTg^{-1}$ belongs to the finite-index group. One chooses one representative per $\Gamma$-class, not all representatives for a second count. Let $w=w_N(g)$ be the positive primitive width. The project [normalizedScaling L27–42, unit width L136–183](https://github.com/UyNewNas/goldbach-formalization/blob/006f54eb3e989d6c91cbad2a97131019a7056dfd/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3Gamma0GeneralCuspUnitPeriod.lean#L27-L42) uses


$$
\sigma_g=g\begin{pmatrix}\sqrt w&0\\0&1/\sqrt w\end{pmatrix},\qquad
\sigma_g^{-1}\overline\Gamma_{\mathfrak a}\sigma_g
=\{t\mapsto t+n:n\in\mathbb Z\}.
$$


This is exactly a classical width-one scaling. A different width-one scaling for the same representative differs on the right by a horizontal translation: it fixes infinity, so its positive dilation multiplies the period group $\mathbb Z$ onto itself and must be 1. A different representative of the same cusp class adds a left $\Gamma$-action. Thus the unit-period integral


$$
m_g(f;y)=\int_0^1 f\big(\sigma_g(x+iy)\big)\,dx
$$


and the incomplete Eisenstein seed below do not change under either choice. The integral is the project frameFourier at frequency zero, since its phase at zero is 1; [source L19–31](https://github.com/UyNewNas/goldbach-formalization/blob/006f54eb3e989d6c91cbad2a97131019a7056dfd/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3ActualFrameL2Fourier.lean#L19-L31). All integral frames implies all classical cusp representatives and conversely by these two invariances. The project a.e. $dy$ and classical a.e. $dy/y^2$ on $y>0$ are equivalent, without moving coefficients or changing the inner product.

## 2. Exact test vectors and legal unfolding for arbitrary measurable f

For one cusp $\mathfrak a$ and any $\psi\in C_c^\infty(0,\infty)$, extend $\psi$ by zero to $\mathbb R$ and define


$$
E_{\mathfrak a,\psi}(u)=\sum_{\overline\Gamma_{\mathfrak a}\gamma\in\overline\Gamma_{\mathfrak a}\backslash\overline\Gamma}
  \psi\!\left(\Im(\sigma_g^{-1}\gamma u)\right).
$$


No global choice of strip representatives can duplicate a translation: for each left coset choose any single $\gamma$; then among all $P_n\gamma$, $P_n=\sigma_g T^n\sigma_g^{-1}$, exactly one has $\Re(\sigma_g^{-1}P_n\gamma u)\in[0,1)$, and it leaves the imaginary part unchanged. Therefore the same sum equals the full effective group Poincaré series of $\mathbf1_{[0,1)}(x)\psi(y)$ transported by $\sigma_g$. This is the existing frameZeroSeedL2 at zero (after a.e. representative), with no multiplicative width or factor from $-I$; cf. [exact source L21–48,60–79](https://github.com/UyNewNas/goldbach-formalization/blob/006f54eb3e989d6c91cbad2a97131019a7056dfd/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3ActualFrameZeroSeedMellinResidue.lean#L21-L48). The project test HeightSeed includes every such smooth compact cutoff, with unweighted $\psi$ in physical y; no log-height substitution is necessary. One can reuse the already established frameZeroSeedL2_inner_eq_fourier and its L² integrability, or establish absolute unfolding separately as follows.

Write $\mathrm{supp}\psi\subset [a,b]$ with $0<a<b<\infty$. A classical fundamental domain $D$ is a finite union of $\eta D_1$, with $D_1$ a standard modular fundamental domain $(|x|\le1/2,\ y\ge\sqrt3/2)$, up to null boundaries. For $u=\eta v$, $v=x+iy\in D_1$, each $g^{-1}\gamma\eta$ has primitive integral bottom row $(c,d)$, and distinct left cusp cosets have distinct rows modulo sign: equal rows force their ratio to be $T^k$ (or $-T^k$), so the original ratio belongs to the actual cusp stabilizer. A term on the support must obey


$$
a\ \le\ \Im(\sigma_g^{-1}\gamma u)
       =\frac{y}{w\,|cv+d|^2}.
$$


For $c\ne0$, $c^2 y^2\le |cv+d|^2\le y/(wa)$, so $y\le 1/(wa)$, $c$ is bounded using $y\ge\sqrt3/2$, and $|d|\le |c|/2+1/(wa)$. For $c=0$, primitivity gives $d=\pm1$. Consequently the number of nonzero summands is uniformly bounded on $D$; $E_{\mathfrak a,|\psi|}$ is bounded and $E_{\mathfrak a,\psi}\in L^2$. This also proves pointwise finiteness/readiness for Tonelli.

For any $f$ in Step 1, 


$$
\int_D |f(u)| E_{\mathfrak a,|\psi|}(u)\,d\mu(u)
  \le \|E_{\mathfrak a,|\psi|}\|_\infty
       \mu(D)^{1/2}\|f\|_{L^2(D)}<\infty .
$$


Thus expand the countable coset sum in pairing, use the invariant $f$ and hyperbolic measure to change variables, and unfold the translates $\gamma D$, which tile a fundamental domain of $\overline\Gamma_{\mathfrak a}$ up to null sets. Pull back by $\sigma_g$ to the width-one strip. With the Lean convention conjugate-linear in the first variable, this gives


$$
\begin{aligned}
 \langle E_{\mathfrak a,\psi}, f\rangle_{L^2}
 &=\sum_{\overline\Gamma_{\mathfrak a}\gamma}
      \int_D \overline{\psi(\Im(\sigma_g^{-1}\gamma u))}\,f(u)\,d\mu(u)\\
 &=\int_{\overline\Gamma_{\mathfrak a}\backslash\mathbb H}
      \overline{\psi(\Im(\sigma_g^{-1}u))}\,f(u)\,d\mu(u)\\
 &=\int_0^\infty \overline{\psi(y)}
      \left[\int_0^1 f(\sigma_g(x+iy))\,dx\right]\,\frac{dy}{y^2}.
\end{aligned}
$$


For each compact height interval $K\subset(0,\infty)$, choose a nonnegative smooth compact cutoff equal to 1 on $K$ and apply the same absolute estimate. Then $f(\sigma_g(x+iy))$ is integrable on $[0,1]\times K$ with measure $dx\,dy/y^2$; by a countable exhaustion, $m_g(f;y)$ is defined a.e. and is locally $L^1(dy/y^2)$. This justifies actual Fubini, including for f that is not smooth/bounded; do not apply a formal Fourier expansion to this f. In the converse direction, if all the displayed pairings vanish, $m_g(f;y)/y^2$ is a locally integrable distribution annihilating every smooth compactly supported test, hence it is zero a.e. and then so is $m_g$. This verifies equality of the two spaces, not just necessity for eigenfunctions.

## 3. Removal of the full noncuspidal spectrum, and the finite hApprox

Let $\mathcal E$ be the **norm closure of the span of these incomplete Eisenstein series for all genuine cusps and all test functions**. By Step 2 the all-frame hypothesis gives $f\perp\mathcal E$. The cited Iwaniec (3.16) identifies $\mathcal E^\perp=C_{\mathrm{cl}}$, the closed classical cusp Hilbert subspace used by the basis theorem. This is not an assumption that the measurable f is smooth or already in the smooth-cusp closure; it is a consequence of pairings and an explicitly cited $L^2$ decomposition. In particular no residual pieces are silently omitted: for one test, (7.12) gives the whole sum


$$
E_{\mathfrak a,\psi}(u)=
 \sum_{1/2<s_j\le1}\widehat\psi(s_j)\mathrm{Res}_{s=s_j}E_{\mathfrak a}(u,s)
 +\frac{1}{2\pi i}\int_{\Re s=1/2}\widehat\psi(s)E_{\mathfrak a}(u,s)\,ds,
 \quad\widehat\psi(s)=\int_0^\infty\psi(y)y^{-s-1}\,dy .
$$


The residue at $s=1$ is the constant line; the others, if any, are retained. If using the normalized continuous projection rather than the unsymmetrized Mellin expression, (7.14) couples all cusps and has $1/(4\pi i)$, not $1/(2\pi i)$. Theorem 7.3 identifies the closed span with residual and continuous parts together, so annihilating this whole test class removes both, including constants. No pairing of arbitrary $f$ with a non-$L^2$ individual Eisenstein generalized eigenfunction is used; there is no need to formally re-prove Mellin contour shift or the continuous decomposition to get Step 2.

Now take the actual chosen $L^2$ orthonormal basis $\phi_{N,r}$ of $C_{\mathrm{cl}}$ from the registered Maass spectral input. This argument holds for any such actual complete basis and hence the particular one to be used in downstream normalization; it does not upgrade an arbitrary incomplete orthonormal family to a basis. For every $\varepsilon>0$, by Theorem 4.7's norm convergence choose a finite set $S$ such that


$$
\left\|[f]-\sum_{r\in S}\langle \phi_{N,r},[f]\rangle_{L^2}
              [\phi_{N,r}]\right\|_{L^2(\overline\Gamma\backslash\mathbb H)}
 <\varepsilon .
$$


The forward norm-preserving restriction $T=\texttt{quotientL2ToReducedCarrier}$ maps this sum to the identical finite linear combination of the restricted carrier representatives, with the exact same norm/error and coefficients. This is literally hApprox in V4MaassSameFamilyInputs L44–55. If one instead targets the quotient inclusion directly, V4MaassComplete L47–99 already uses the same forward $T$ and the accepted zero-mode iff; there is no new global inverse or M.smooth obligation forced by this route.

## Minimal formal integration, not performed

- The shortest eventual integration is a single same-space bridge at the classical input boundary: an existing or explicit, permitted reference declaration for the classical cusp subspace as the orthogonal complement of the closed span of its *actual* incomplete-Eisenstein tests, with ON-basis density on that precise subspace for the given indexed family; identify those tests with zero-frame seeds and eliminate the anonymous hApprox using accepted pairing/zero-mode and norm transport. Do not introduce an extra unconstrained hApprox-style assumption or a new spectrum, or formalize the whole Iwaniec theorem. Its source statement is the domain-resolved form of the existing declared external classical theorem, not an additional independent conjecture.
- Within the accessible pinned F041 sources I did **not** find an already accepted Lean external declaration exposing the Iwaniec (3.16)/(4.7) space bridge for the real classical family. A constructor from a named external theorem needs the project external-input registry and an approved typed import/binding; if there is no such declaration yet, this note is a strict mathematical derivation relative to the named classical source, not Lean verification. Existing objects only prove the implication from hApprox. No short executable Lean candidate is asserted without the missing typed classical source.
- Do not mark P24/P25, P55/P56, actual same-basis R/RE spectral/trace/normalization hypotheses, or F041 as closed. This proof discharges only the mathematical content of the hApprox space approximation, not those independent inputs. No F043 expansion, global inverse rebuild, numerical job, or compiler dispatch.

## Independent confirmation (2026-12-21)

A separate reviewer checked the cited Lemma 3.3, (3.16), Theorem 4.7/(4.15), Theorem 7.3, and the actual project representation. `Gamma0EffectiveActionKernel` establishes the kernel `{±I}`; `complexPoincare` sums over `effectiveGamma0 N`; `frameZeroSeedL2` uses the same quotient representative. The width-one half-open fundamental strip selects precisely one effective cusp translation in each left coset. The independent check confirms local integrability, unfolding, the full incomplete-Eisenstein orthogonal complement and same-basis norm expansion, conditional only on the originally registered complete classical cusp basis. No new independent spectral hypothesis was added. This is mathematical source verification, not a compiled Lean binding; F041 remains open at the typed external interface and other same-family inputs.
