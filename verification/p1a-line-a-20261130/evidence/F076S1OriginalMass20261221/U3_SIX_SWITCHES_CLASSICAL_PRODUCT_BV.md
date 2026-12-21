# F078/S1: six true fixed-Q U3 switches via classical product BV, seven retain the original PP cut

## Exact scope and status

This is the same original classical U3 seed subfamily as [the Γ1–Γ8 audit](https://github.com/UyNewNas/goldbach-formalization/commit/1dad4c6854ca68d99a5e26da39ffabf6a5f6f6d5): $B=p_t$ prime not dividing even $N$, $\sigma=1$, $\lambda=1/2-\delta$ fixed with $0<\delta<10^{-3}$, $Q=N^\lambda$, $t=\log_N B\in[\lambda-Sa,1/3)$, $a=417/5000$, $S=11/5$, $L=\lambda-t$, $\alpha=(1-t)/L\ge A=50000/13761$. Use the original actual $\Theta_Q$ of this family and $H_N=C_N N/\log^2 N$.

On this family only, the frozen switched costs of **Γ16, Γ17, Γ18, Γ19, Γ20, Γ21** follow mathematically from the ordinary below-half **bilinear product** BV theorem plus the ordinary Rosser upper density, even though the original specified prime prefix can itself be larger than $Q$. This does **not** verify the manuscript's universal positive product proposition, original enhanced coefficient, enhanced U3, or universal F078 seed. Γ9–Γ15 remain open under the exact frozen fee. No new Lean, no numeric replay, no compiler call; declared classical input distinct from owned Lean receipt.

## Genuine switched coefficients

Take literal [ordered switch words (sv:switch-domains)](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L661-L686) and [mass/fee (sv:full-switched-mass), (sv:switch-mass-bounds)](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L778-L840). If $u_j=\log_{Q/B}q_j,\ U=\sum_j u_j,\ w=u_{r-1}$, the true row is $(B,q_1,\ldots,q_r,k)$ with original ordered genuine prime labels $q_j$, $k$ a positive integer rough at $q_{r-1}$, and $m=Bq_1\cdots q_r k<N$, with observed prime $N-m$. Counts retain every labelled row with its actual weight and are never converted to plain integer indicators. Squarefree restriction/collision removals in the original word only decrease a positive count. All factors of $m$ have fixed exponent lower bound $\eta_0>0$. Even without a clean-up, for a fixed $m$ the number of possible ordered prime-label words is $O_{\eta_0,r}(1)$ by the number of prime factors with multiplicity; each determines $k$. The literal $k=1$ rows satisfy $m\le N^{1-\kappa_1}$ with $\kappa_1=(\lambda-1/3)(A-6b)>0$ and hence are negligible by the same multiplicity. They were not assumed absent; frozen Γ20/21 unit-surface charges are retained as nonnegative allowances.

For a fixed small outer mesh parameter $\varepsilon_0>0$, subdivide the $t$ support into disjoint fixed cells of width at most $\varepsilon_0$. In each cell replace each physical exponent range $L[a_i,a_j]$ by its lower/upper envelope over that cell. Preserve all prime ordering, all distinctness between the $q_j$, and the exact rough test $P^-(k)\ge q_{r-1}$, which are now independent of $B$. Excluding $B\mid N$ remains in the genuine $B$ support. Crossing $B$ with some factor of $k$ may be included in this positive outer source; this adds no more than $O(N^{1-\eta_0})$ weighted primality rows and does not affect the upper main calculation. All real rows are included once before enlarging ranges, not stripped or replaced.

Remove the original rows $m<N^{1-\kappa}$ at cost $O(N^{1-\kappa})$, with fixed $0<\kappa<\min(\delta,\kappa_1)$. Subdivide each true $B$ cell by disjoint intervals $I=[P,(1+\varepsilon_0)P)$ of multiplicative ratio $\le1+\varepsilon_0$, then take the paired independent range

$$
\frac{N^{1-\kappa}}{(1+\varepsilon_0)P}\ \le n=q_1\cdots q_r k\ \le \frac{N}{P}.
$$

Split this $n$ range dyadically. This covers the retained actual $m<N$ rows. Every enlarged product is between $N^{1-\kappa}/(1+\varepsilon_0)$ and $(1+\varepsilon_0)N$. At fixed $B$, the enlarged upper endpoint for $k$ is no more than replacing $N/B$ by $(1+\varepsilon_0)N/B$; no assertion about an unweighted residual count is being used as a signed estimate.

## Classical signed product AP independently of original rho

On each product box use $\beta(B)$ equal to the actual prime indicator on its $B$ interval excluding divisors of $N$, and $\alpha_*(n)$ equal to the number of genuine ordered slots $q_j$ and rough $k$ just described, with product $n$ (unweighted original seed). Thus its coefficient is exactly $\beta*\alpha_*$ for that enlarged box, with $\|\alpha_*\|_2\ll \sqrt{V}$, $\|\beta\|_2\le\sqrt{P}$, where $V,P$ are its dyadic lengths up to fixed factors. Both lengths are at least fixed positive powers of the complete local product scale $x=PV$: $B$ lies between constant-power $N^{.315}$ and $N^{1/3}$, and the complementary group has length $\gg N^{1-\kappa-1/3}$. The exponent and all residual bounds hold before applying the theorem.

Use [Bombieri–Friedlander–Iwaniec 1986, Theorem 0(b), (1.5)](https://doi.org/10.1007/BF02399204), specifically the **below-half bilinear** result and its exact coprime mean; [author article PDF, (A1)/(A2)/(1.5)](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6385-11511_2006_Article_BF02399204.pdf#page=4). Its auxiliary-coprimality SW condition is paid by the true $\beta$ axis: on its interval the unweighted prime SW absolute error is $O_A(P\log^{-A}P)$ for small modulus, using endpoint subtraction, uniformly in the interval; large moduli beyond fixed log powers give the same shape trivially by the integer AP bound and $1/\varphi(q)\ll\log\log(3q)/q$. Excluding primes dividing $N$ removes $O(\log N)$, and excluding an auxiliary integer $e$ removes at most $\tau(e)$ primes. For the required norm-scaled version, if $\#\operatorname{supp}\beta=T\le P\log^{-2A}P$, use the trivial bound $2T\le2\sqrt{P}\|\beta\|_2\log^{-A}P$; otherwise the stated absolute SW bound with a larger log exponent implies the norm bound, absorbing auxiliary divisor and $O(\log N)$ losses. This works uniformly for partial endboxes; a zero sequence contributes nothing.

Theorem 0(b) is used in its full-rectangle, not sharp-hyperbola, form. In BFI, p.204 defines $m\sim V$ as $V<m\le2V$, and (A1) retains its scale $x_0=PV$; (1.1) by itself instead defines sharp cutoff $m\le x$. The actual full rectangle is the $\Delta_{\alpha\times\beta}$ in Theorem 0(b), as is independently explicit from the product of the complete one-variable character sums at the start of its proof (p.213) and the exact full-rectangle coprime difference in (3.1), p.214. In particular one may identify that rectangle difference at scale $PV$ with $\Delta_{\alpha*\beta}(4PV;d,a)$ in the notation of (1.1), since $mn\le4PV$ throughout, but one does **not** change the (A1) scale to $4PV$. One can use half-integer dyadic endpoints to ensure each integer support lies in BFI's open-left, closed-right convention. Directly, (2.4)–(2.7) yield the large-conductor bracket $D+\sqrt P+\sqrt V+\sqrt{PV}/F$ and the small-conductor bracket $\sqrt{PV}\,F^{3/2}(\log P)^{-A'}$, each up to logarithm powers and both norms. Choosing $F=(\log x_0)^J$ and then $A'$ large gives the following claimed savings under our fixed powers, regardless of star/cross notation.

Now $D=\lfloor Q\rfloor\le x^{1/2}\log^{-C}x$ for every required fixed $C$, since $\kappa/2<\delta$. By BFI each box has absolute $\sum_{d\le D}\max_{(a,d)=1}|\Delta(d,a)|\ll_A x(\log x)^{-A}$ with exact mean $\varphi(d)^{-1}\sum_{(Bn,d)=1}W(Bn)$. The residue $a=N$ can thus vary with $N$ and the argument is **not** a center average. Summing the fixed outer cells and $O_{\varepsilon_0}((\log N)^2)$ product boxes preserves an error $O_{A,\varepsilon_0}(N(\log N)^{-A})$ at every fixed $A$ after choosing a larger exponent per box. This gives a legitimately signed estimate after multiplication by any single actual $|\rho_d|\le1$ supported on the allowed moduli. Physical modulus is $d$ for the complete moving product, not $Bq_1\cdots q_r d$ for a fixed receiver. No $M>Q$ row is omitted.

Take the actual **new classical unsigned pointwise majorant with signed coefficients** $R_d^+(N;D,z)$, ordinary Rosser weights on sieve primes below $z=\sqrt D$ and not dividing $N$, at $s=2$. The pointwise divisor sum is nonnegative for every integer argument, also on the enlarged $m\ge N$ collar (argument zero satisfies the finite divisor-sieve inequalities directly). It majorizes all true prime complements except $p<z$, whose original count is $O(z)=o(H_N)$ by bounded multiplicity. Use this **same** signed $R_d^+$ in the main sum and in the product BV error. Its verified older mathematical components are [Rosser physical upper sandwich and cap](https://github.com/UyNewNas/goldbach-formalization/blob/9e60c97c912cbc1cef58f5995a0dee4fcfc292c9/ImbalancedChen/CurrentChenQuotientUpperRosser.lean#L22-L39) and [uniform rectangle](https://github.com/UyNewNas/goldbach-formalization/blob/9e60c97c912cbc1cef58f5995a0dee4fcfc292c9/ImbalancedChen/CurrentChenRosserUpperRectangle.lean#L114-L123), with [source SHA-bound owned strict/stock receipt](https://github.com/UyNewNas/goldbach-formalization/blob/b0c52e8c088bc0c586e7e7c2e676b97f221f067a/verification/proof-continuation/2026-10-15/audits/20261015T100305795111Z/receipt.json); the BFI switched product binding is classical mathematical, not a kernel receipt.

The uniform Euler product and $A_+(2)=1$ give

$$
\sum_d\frac{R_d^+}{\varphi(d)}
\le (4/\lambda+o(1))\,\frac{C_N}{\log N}.
$$

The coprime-to-full-mean replacement is absolute: for every prime $\ell$ of a box word use $\sum_{\ell\mid d}|R_d^+|/\varphi(d)\ll\log(2D)/(\ell-1)$ and boundedly many prime factors, so the replacement costs $O(X_W N^{-\eta_0}\log N)=o(H_N)$ for $X_W=O(N/\log N)$. This is the same algebraic correction as [the frozen positive product proof](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L359-L407), but using a different actual coefficient with its own density, not grafting the manuscript's $K$ onto it.

## True book-keeping and comparisons

Set $I_i=\int_{\mathcal D_i}d\boldsymbol u /(w\prod_j u_j)$ on the exact original full ordered exponent box. Every true non-unit rough argument has a uniform lower bound

$$
(\alpha-U)/w\ \ge A/b-6=2494/1251>1/c_\omega,\qquad c_\omega=70893/125000.
$$

The strict margin persists in the outer meshes for $\varepsilon_0$ sufficiently small because $L,w$ stay bounded away from zero; the cap enlargement can only increase the available logarithmic endpoint. The original Buchstab envelope therefore gives $\omega\le c_\omega$ throughout. The uniform classical rough-count asymptotic on this compact argument range away from $1$ bounds the outer unsifted mass (before primality), for fixed $B$, by

$$
\frac{(1+\varepsilon_0)N}{B L\log N}\big[c_\omega I_i+O(\varepsilon_0)+o_{\varepsilon_0}(1)\big].
$$

Here fixed boxes in the physical prime exponents are evaluated by reciprocal prime Mertens; upon the actual $L$ change of coordinates each $dy_j/y_j$ equals $du_j/u_j$. The extra outer boxes have uniformly $O(\varepsilon_0)$ weighted volume: each forbidden region lies in a width-$O(\varepsilon_0)$ strip about one of the finitely many affine label walls on a bounded positive box, with bounded integrand. The $k=1$ exception is paid separately by the power argument above. Taking the upper bound with the exact $B$ range and sending $N\to\infty$ before $\varepsilon_0\downarrow0$, then using $C_{NB}/\varphi(B)=C_N/(B-2)$, yields

$$
X_W \ \lesssim\ \frac{\Theta_Q\log N}{4C_N}\,c_\omega I_i.
$$

The notation means a limsup of the normalized mass along even $N$, after the two limits; errors in the final upper bound are absolute. Combining the same-coefficient estimate yields

$$
\Gamma_i \le \frac{\Theta_Q}{4}\,(4c_\omega/\lambda)\,I_i+o(H_N).
$$

For **Γ16–Γ21**, $I_i$ is bounded by the first (non-unit) term of frozen $\widehat M_i$: use $1/w\le\phi_2$ for 16/17 and $1/w\le\phi_3$ for 18–21 and the exact reciprocal logarithmic ordered volumes. Their conservative frozen unit terms may only enlarge the allowance. We checked exactly $4c_\omega/\lambda<283572/62375<K_{\rm seed}=681/100$. Thus each gets its original positive fee $\Gamma_i\le(K_{\rm seed}/4)\widehat M_i\Theta_Q+o(H_N)$ independently, with no use or credit for the universal actual same-$\rho$ positive product bound.

For **Γ9–Γ15**, each frozen $C_i=c_\omega$ (the least of the listed $m_i$ is $m_{14}=3136/1765>1/c_\omega$), and the frozen costs here are exactly the integrated positive kernel $I_i$ times $K_{\rm seed}c_\omega/4$. Even computing the exact actual Buchstab weight cannot pay these seven by the above coefficient: each entire domain is in the non-unit rough regime, where $\omega\ge1/2$ (first-interval formula and delay equation). The normalized main charge using the same coefficient and exact unsifted mass would therefore be at least $(2/\lambda)I_i>4I_i$, compared with $K_{\rm seed}c_\omega I_i=(48278133/12500000)I_i<4I_i$, before the common $1/4$. This is an exact obstruction to **this** below-half Rosser majorant estimate, not a lower bound on actual prime rows or a claim no alternative estimate can work. No need for further numerical integration of these seven.

The missing original-estimate supplier for Γ9–Γ15 remains the correlation with the manuscript's actual $\rho_N^{up}$ with density $K$: its geometry is admissible (all original factors of fixed positive exponent, bounded rank, real ordered family with only geometric restrictions after relaxing negligible arithmetic exclusions), but no owned same-coefficient signed complete-product AP provider is accepted for that frozen use. Merely having the upper density, a conditional spectral library, or ordinary **single-prime** BV is not that supplier. This worker has not re-run Lean or any certificate; F078 and S1 still open.
