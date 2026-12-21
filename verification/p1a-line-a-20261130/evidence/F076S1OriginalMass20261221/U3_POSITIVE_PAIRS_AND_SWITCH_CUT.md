# F078/S1: original fixed-Q U3 ordinary upper terms and first untouched switch cut

## Scope

Only the original classical U3 seed subfamily, with fixed $0<\delta<10^{-3}$, $\lambda=1/2-\delta$, $Q=N^\lambda$, $a=417/5000$, $S=11/5$, $B=p_t$ prime not dividing even $N$, $t=\log_NB\in[\lambda-Sa,1/3)$, $L=\lambda-t$, and the original $\sigma(B)=1$. This is not the enhanced U3 range, U4, Y6, a substitution of another level, or a general weak theorem. Use the original marked parent $\Theta_Q$ and $H_N=C_NN/\log^2N$. In particular, $L\ge\lambda-1/3>0$ uniformly. Earlier [three negative singleton lower bounds](https://github.com/UyNewNas/goldbach-formalization/commit/f6496f9449ba2e89fa5b50bb93ae06626f5308bd) are not replayed.

[Frozen domains and quotient cutoffs](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L584-L686), [signed costs](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L746-L854), [classical license and seed tuple](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L875-L920). Here $a_0=50/227,\ a_1=100/353,\ a_2=10/29,\ a_3=25/61,\ b=5/11$.

## Exact positive pairs: $\Gamma_5^+,\Gamma_6,\Gamma_7,\Gamma_8$ and the original charged corner $\Gamma_5^-$

For each literal original row set $q_1=R^u<q_2=R^v,\ R=Q/B$ (distinct actual primes), set $M=Bq_1q_2$, $E=L(1-u-v)$, $D=\lfloor Q/M\rfloor$. The physical cutoff is $y=N^{La_0}$ in $D_5^\pm,D_6$, and $y=q_1=N^{Lu}$ in $D_7,D_8$. The original quotient count on the true $p<N$ prime carrier is bounded above by the quotient count at

$$
z_*=\min(y,\sqrt D),\qquad s_*=\frac{\log D}{\log z_*}.
$$

This is comparison of two sieve cutoffs on the same rows, not a change of action, weight, level, or child feedback. We have $E\ge L/11$ (the enclosing bound $u,v\le b=5/11$ suffices), a uniform positive lower bound on $\log_Nz_*$, and $2\le s_*\le s_0-2=127/50<3$ since $y\ge N^{La_0}$ and $u,v\ge a_0$. The rectangle theorem is applied with exactly the integer $D$: the real level $N^{s_*\log_Nz_*}=D$ has natural ceiling $D$. All its active moduli are thus $m=M d\le Q$. The Rosser upper main is uniformly $(2e^\gamma/s_*+o(1))V_N(z_*)$ on this compact interval, using $A_+(s_*)=1$.

Each active $d$ has its prime factors $<z_*\le q_1$; $B>q_2>q_1$. For the first inequality, $t\ge\lambda-Sa>.315$ and the appended exponents are at most $Lb\le Sa/S=a=.0834$. Hence the three largest distinct prime factors of $m$ recover the unique triple $B,q_2,q_1$ and recover $d$. Fix one pair region at a time (preserving multiplicity between different summands); then the merged original signed coefficient has absolute value at most one. Its full coprime modulus count is therefore bounded by the standard absolute prime BV remainder at $Q<N^{1/2}/\log^A N$ for every fixed $A$ eventually. This is a fixed-$N$ residue $N\bmod m$ application; no $N$ averaging, no above-half PP, and no weighting constant from a different state.

The original squarefree restriction only decreases a positive count. More quantitatively, every prime factor on the original retained rows is at least $N^{\eta_0}$ for a fixed $\eta_0>0$ (take any $\eta_0<(\lambda-1/3)a_0$); integers with a repeated prime in this range have count $O(N\sum_{p\ge N^{\eta_0}}p^{-2})=O(N^{1-\eta_0})$. Each integer gives boundedly many $(B,q_1,q_2)$ assignments, since it has at most $\lfloor1/\eta_0\rfloor$ prime factors with multiplicity. This also pays any collision with the prefix; originally specified labels are already distinct and ordered above. The only original primes $p$ interacting with a center divisor are $p\mid N$. Their omission costs at most $O(Q\log N)$ even by the injective bounded-modulus expansion, or $O(\log N)$ in the actual clean labelled carrier by the bounded multiplicity bound; even $N>2$ is not prime. Sieve prime $\ell=2$ never enters the coprime product since $2\mid N$. For a possible original quotient $1$, there are at most $O(Q)$ exact products $M\le Q$ in a pair family; it may either remain in the upper sieve or be paid separately, not both.

Euler Mertens in the uniform range gives

$$
V_N(z_*)=(2 e^{-\gamma}+o(1))\frac{C_N}{\log z_*}.
$$

The coprime center factors not below $z_*$ are $O(1)$ in number, with individual local error $O(z_*^{-1})$; the marked primes all lie at or above the physical cutoff. Thus $C_N$ can be replaced here by $C_{NM}$ with relative $1+O(N^{-\eta_0})$. Because $s_*\log z_*=\log D=E\log N+O(N^{-E})$, the fixed-triple main is

$$
(1+o(1))\frac{4\,\operatorname{li}(N) C_{NM}}{\varphi(M)L(1-u-v)\log N}.
$$

Writing $m_B=4\operatorname{li}(N)C_{NB}/[\varphi(B)L\log N]$, this is $(1+o(1))m_B/[(q_1-2)(q_2-2)(1-u-v)]$, using the exact singular ratios for distinct center-coprime large primes. Replacing $1/(q_i-2)$ by $1/q_i$, and removing the bounded set of center conflicts, is a relative-scale negligible error under the original positive lower exponents and bounded reciprocal prime masses. Fixed finite boxes in $(t,\log_N q_1,\log_N q_2)$ before the limit cover the affine exponent walls, including $v+2u=1$, by strips with mass tending to zero; the change of variables yields $dy_1\,dy_2/(y_1y_2)=du\,dv/(uv)$ at each $t$. The bounded kernel is continuous on the bounding box with $1-u-v$ bounded away from zero. The resulting genuine positive upper bound for each $D$ is

$$
\Gamma_D\le\Theta_Q\iint_D\frac{du\,dv}{uv(1-u-v)}+o(H_N).
$$

This is exactly the original ordinary upper kernel for $D_5^+,D_6,D_7,D_8$.

For **this classical fixed-$Q$ family only**, the same proof works on $D_5^-$: it uses no selected-complement enhanced theorem and does not give a $D_5^-$ feedback. There $u,v<a_2$, so pointwise the kernel multiplier is at most $1/(1-2a_2)=29/9$. The original charged seed cost satisfies

$$
K_{\rm seed}c_\omega s_0/4
=\frac{10959136191}{2500000000}>\frac{29}{9}.
$$

Consequently charge the frozen positive cost once, without installing another summand, enhancing the frozen functional, or using PP for this corner of this scope. The original general/enhanced proof and signed budget are untouched.

## $\Gamma_1$ ordinary components

For each $r\in\{s_0,\phi_1\}$, take the literal parent cutoff $z=R^{1/r}$ and $D=\lfloor Q/B\rfloor$. Then $s_B=\log D/\log z=r+o(1)$ uniformly, in an interior compact rectangle $1<s_B<5$. The same actual coefficient licenses its own normalized continuous upper factor $A_+(s_B)$, not the constant $1$ at these arguments. Only the largest prime $B$ is now needed to recover $B,d$ because every sieve prime is below $z<B$. The same absolute BV and Euler normalization give $\Phi_r\le A_+(r)\Theta_Q+o(H_N)$, using continuity of $A_+$ at these fixed arguments. Hence $\Gamma_1\le[4A_+(s_0)+A_+(\phi_1)]\Theta_Q+o(H_N)$, with unchanged sign and coefficients. This proves the base costs, not preceding-generation weak/strong feedback for a parent or child.

## Historical exact verifications versus new mathematical binding

The old **owned kernel** [receipt b0c52e8c…](https://github.com/UyNewNas/goldbach-formalization/blob/b0c52e8c088bc0c586e7e7c2e676b97f221f067a/verification/proof-continuation/2026-10-15/audits/20261015T100305795111Z/receipt.json) has stock exit 0 and complete census for both:
- [CurrentChenRosserUpperRectangle L114–123](https://github.com/UyNewNas/goldbach-formalization/blob/9e60c97c912cbc1cef58f5995a0dee4fcfc292c9/ImbalancedChen/CurrentChenRosserUpperRectangle.lean#L114-L123), source SHA256 becc0672daccfed65e904d1c43d4eb8de47b27bc78345ae5f613192f71b72abe, .olean 2d63b10887ae0ecfd4a9a4feb92b267d2f5d32b418d87352e23b7cbce9968862.
- [CurrentChenQuotientUpperRosser L69–104](https://github.com/UyNewNas/goldbach-formalization/blob/9e60c97c912cbc1cef58f5995a0dee4fcfc292c9/ImbalancedChen/CurrentChenQuotientUpperRosser.lean#L69-L104), source SHA256 0b0c5f1b6195412c81b15dd81ab3ee4c4664b5e2c83f073921e78e9aa7249c13, .olean 02333e7ee39ec345c28a2351dc9b7661a985e75b6218271d51937c35d0e38e0c. Axiom census has only the standard three foundational axioms in the named statements.

The source bytes were SHA256 checked against the owned receipt, and the seed-budget fraction, all thirteen simple switch suprema and the two compact bounds were checked with Python Fraction; no grid or Lean executed. The [historical one-prime finite mean](https://github.com/UyNewNas/goldbach-formalization/blob/b0c52e8c088bc0c586e7e7c2e676b97f221f067a/ImbalancedChen/CurrentChenSinglePrimeUpperFiniteMean.lean#L208-L238) takes a different log-margined $Q$ and fixed root cutoff. Do not claim it directly instantiates the revised pair or seed parent cutoff. The above unique-row, cutoff comparison and Mertens hitches are the **new mathematical binding**; they were not submitted as a Lean theorem or verified by a new kernel replay.

## $\Gamma_9$–$\Gamma_{21}$: exact remaining switch cut

Preserve original [switch chart and rank](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L661-L686) and [ordinary mass/fee normalization](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L778-L840). Each original true prefix $M=B\prod_j q_j$ on its same labelled ordered region has $M=N^{t+LU}$ with $U=\sum_j u_j,\ w=u_{r-1}$; exact original switched rows are $m=Mk<N$, $k$ has no prime factor $<N^{Lw}$, and $N-m$ is prime. This is a sum with true sorted prime labels, not a sum over invented multiplicities; split $k$ into a finite number of ordered prime slots if applying the manuscript product family. The non-unit layer needs $U+w\le\alpha$. Here $\alpha=(1-t)/L\ge(2/3)/(Sa)=50000/13761>7b$, so every original region is strictly inside that real inequality and the leading unit surfaces $U=\alpha$ are empty for this actual root subfamily. This does not rule out literal rows with $k=1$: $\alpha-U\ge 50000/13761-30/11>0$ and $L\ge\lambda-1/3$ imply $M\le N^{1-\kappa}$ for the fixed $\kappa=(\lambda-1/3)(50000/13761-30/11)>0$. Bounded true label multiplicity per $M$ then pays all those integer rows by $O(N^{1-\kappa})=o(H_N)$, independent of whether the complement is prime. The frozen conservative $\widehat M_{20},\widehat M_{21}$ still keep their unit terms; don’t delete them for other families.

All thirteen original regions contain open subsets $U>1$. Their least supremum is $2a_1+b=1+82/3883$ (region 12, attained only in the closure of its strictly ordered corner), so take a strict fixed positive subbox with $U>1$ and true primes (PNT) in each region. There $M>Q$ already before any residual sieve divisor, with non-unit rough quotient space since $U+w<\alpha$. Thus packing into the parent fixed $Q$ for absolute prime BV fails even at $d=1$. This is an exact scope failure for the ordinary above proof, not a claimed impossibility of all classical estimates or a proof of target rows with prime complement. To preserve the existing frozen $K\widehat M_i/4$ mechanism, the separate [positive product proposition](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L359-L407) needs the same original positive majorant coefficient in its pointwise inequality, reciprocal-totient density and signed product AP estimate over this switched family. An unsigned product-size estimate, a formal kernel inequality, or an ordinary prime BV estimate does not deliver that distribution/constant. No exact accepted receipt for the complete matched switch supplier is asserted here. The untouched ordinaryBase cut for this fixed family is **the original positive switch bound, not the ordinary unshifted pair boundary**. F078 and S1 are open.
