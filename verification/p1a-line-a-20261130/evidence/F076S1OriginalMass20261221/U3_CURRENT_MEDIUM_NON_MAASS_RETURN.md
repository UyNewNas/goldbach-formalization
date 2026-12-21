# F078 / S1 U3 Γ9–15: current-medium non-Maaß spectral return

**Scope.** Independent analytic verification of the holomorphic and Eisenstein pieces of the actual reciprocal-kernel return after the previously audited Poisson separation and Fourier chart. It uses the identical frozen $\rho_N^{\mathrm{up}}$, fixed common U3 family and signed coefficient $\beta(u,z)$ of the off-diagonal E2 kernel; it does not change an arithmetic weight. This supplies a local spectral bound, not current-medium, Γ9–15, F078, or a Lean receipt. No compiler, numerical replay, or user resources used.

Frozen sources: [coefficient-appendix, current-medium](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex); [analytic-appendix L588–741](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L588-L741), [L743–801](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L743-L801), [L951–1028](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L951-L1028).

## 1. Actual cusp, signs and packet stride

Keep the original $(\mathfrak a,z)=1$ inherited from $(s_1s_2,\mathfrak a)=1$, with $\mathfrak a=N$ moving, not fixed. On each nonzero Poisson sign block make $m>0$ by simultaneous reversal if necessary, using $S(-m,-b;c)=S(m,b;c)$; write the second index as $\epsilon |\mathfrak a|u$ with $u>0$, $\epsilon=\pm1$. The arithmetic coefficients and common $m$ phase are reindexed exactly as part of that sign split. With $W_z=\begin{pmatrix}0&-1/\sqrt z\\ \sqrt z&0\end{pmatrix}$ and $T_\alpha:w\mapsto w+\alpha$, the frozen scaling matrix is $\sigma_1=T_1W_zT_{1/z}$. In [Drappeau, Lemma 4.3](https://arxiv.org/html/1504.05549#S4.SS1), take $r=z$, $s=1$, trivial character. Its explicit cusp phase gives
$$
 S(m\overline z,\epsilon|\mathfrak a|u;c)=
 e(-\epsilon|\mathfrak a|u/z)
 S_{\infty,1}(m,\epsilon|\mathfrak a|u;c\sqrt z).
$$
Here $W_z$ is unitary on each weight's Petersson space by the slash action of a normalizer of $\Gamma_0(z)$. It is also unitary on each fixed-real-$t$ formal Eisenstein fiber: right composition by $W_z$ sends the cusp Eisenstein series at $\mathfrak d$ to the one at $W_z^{-1}\mathfrak d$, by relabeling the defining cosets and normalized cusp scalings. A change of source-cusp representative amounts to a left automorphism and a right real translation preserving height. Use the normalized formal pairing $(4\pi)^{-1}\langle\cdot,\cdot\rangle_{\rm Eis}$ in [Young, (8.1), (8.3), Proposition 8.2](https://arxiv.org/html/1710.03624v2#S8), in which the cusp basis is orthonormal. This is fiberwise basis independence, not a Petersson norm for a single Eisenstein series. Isolated exceptional $t$ values in choosing a packet basis are irrelevant for its real-$t$ integral.

Choose a basis whose $W_z$-image lies in a single primitive packet per basis vector. For holomorphic weight $k$, use its orthogonal oldclasses (the holomorphic case of [ABL Lemma 3.2](https://arxiv.org/html/2005.13915v1#S3.SS2)); for the continuous component use Young's orthogonal decomposition (8.3) and normalized pairing. The linear transformation changes coordinates in **both** actual arrays together, or only the positive right quadratic norm after Cauchy. It never changes the coefficients of the left $m$ functional; trace and norm invariance are fiberwise.

Write $u=\nu n$ with $\nu=\prod_{p\mid\mathfrak a}p^{v_p(u)}$, $(n,\mathfrak a)=1$, and let $A=|\mathfrak a|\nu$. Then $(A,z)=(A,n)=1$. In a holomorphic primitive packet the normalized coefficient of $d^{k/2}f(dw)$ at $\infty$ is $\mathbf1_{d\mid n}\sqrt d\,C_{k,f}\lambda_f(n/d)$. This follows directly by dividing the classical coefficient by $n^{(k-1)/2}$, with $d\mid z$; $C_{k,f}$ is independent of $n,d$. For the completed primitive pair $E_{\chi_1,\chi_2}^*$ in [Young, Proposition 4.1, (4.2)](https://arxiv.org/html/1710.03624v2#S4.SS1), the corresponding signed nonzero-frequency coefficient of $E_{\chi_1,\chi_2}^*(dw,1/2+it)$, after multiplication of its Whittaker coefficient by $\sqrt n$, is $\mathbf1_{d\mid n}\sqrt d\,\lambda_{\chi_1,\chi_2}(\epsilon n/d,1/2+it)$. Indeed $W_{0,it}(4\pi |n/d|\,d y)=W_{0,it}(4\pi n y)$ and the original $1/\sqrt{n/d}$ becomes $\sqrt d/\sqrt n$. The uncompleted function differs by a scalar depending on the primitive pair and $t$, not on $n$. Both normalized coefficient identities extend to every linear combination within the respective oldclass.

Since $d\mid A n$ iff $d\mid n$, multiplying $n$ by $A$ in either primitive packet multiplies that coefficient by its $\lambda(A)$, by coprime multiplicativity. In the Eisenstein formula the sign $\epsilon$ stays in the unchanged factor $\chi_2(\epsilon)$, not in the positive stride $A$. Deligne gives $|\lambda_f(A)|\leq\tau(A)$; each of the $\tau(A)$ terms in Young's (4.2) has modulus at most one on $\Re s=1/2$, hence $|\lambda_{\chi_1,\chi_2}(A,1/2+it)|\leq\tau(A)$ uniformly in $t$.

For either component, right translation by $1/z$ multiplies the coefficient of a signed index $j$ by $e(j/z)$. Consequently, writing $R$ for the normalized coefficient in either convention, the actual cusp factor is exactly
$$
 e(-\epsilon A n/z) R_{F,1}(\epsilon A n)
   =\lambda_{F|W_z}(A) R_{F|W_z,\infty}(\epsilon n)
   =\lambda_{F|W_z}(A)e(-\epsilon n/z)R_{F,1}(\epsilon n).
$$
For holomorphic forms only $\epsilon=+1$ occurs in the trace. The coefficient facing the unscaled $m$ functional is thus exactly $\beta(\epsilon' \nu n,z)\mathbf1_{(n,\mathfrak a)=1}e(-\epsilon n/z)$ in the frozen cusp, where $\epsilon'$ is the prior sign of $u$ before the reindexing. Nothing is paid for $|a|$ except the explicit Bessel scale and the divisor bound. In particular $\sum_\nu\sum_{z,n:(n,\mathfrak a)=1}|\beta(\epsilon'\nu n,z)|^2$ is at most the original separated $B^2$ (equality within a full signed block), not the sum of the overlapping unfiltered $B_\nu^2$. The number of possible $\nu\ll x^{O(1)}$ supported on primes dividing $|\mathfrak a|$ is $x^{o(1)}$: Rankin gives at fixed $\eta>0$ the bound $x^{O(\eta)}\prod_{p\mid\mathfrak a}(1-p^{-\eta})^{-1}$, whose product is $x^{o(1)}$ since $\omega(\mathfrak a)=O(\log x)$ and $p_j\geq j+1$. This uses only $|\mathfrak a|\leq x^{O(1)}$, not fixed residue.

## 2. Exact positive norm and signed continuous term

Write $R^H=\sqrt{(k-1)!}(4\pi n)^{-(k-1)/2}\psi(n)$. By Drappeau (4.7), if $R_{\rm Dr}^H=\sqrt n\,\rho_{\rm Dr}^H(n)$ then $R^H=\sqrt{4\pi\Gamma(k)}\,R_{\rm Dr}^H$. Inserting this into the exact signed trace [Drappeau, (4.13)–(4.19)](https://arxiv.org/html/1504.05549#S4.SS1), the weight $1/(2\pi)$ in the positive holomorphic norm is exact if the test multiplier is written $\dot\phi(k)/2$. By (4.9) it is the holomorphic Bessel transform of Pascadi (3.18) times $2i^k$, a harmless fixed magnitude.

For Eisenstein $s=1/2+it$, unfolding the periodization of $y^s/(x^2+y^2)^s$ gives its nonzero Fourier transform $2\pi^s\sqrt y\,|n|^{s-1/2}K_{s-1/2}(2\pi|n|y)/\Gamma(s)$. Together with $W_{0,it}(4\pi|n|y)=2\sqrt{|n|y}K_{it}(2\pi|n|y)$ this gives
$$
 \sqrt{|n|}\,\rho_{\rm Dr}^E(n,t)
 = \frac{\pi^s}{\Gamma(s)}\,R^E(n,t),\qquad
 R^E(n,t)=|n|^{it}\varphi(n;s).
$$
The scalar modulus squared is $\cosh(\pi t)$ by the Gamma reflection formula. It cancels exactly the hyperbolic denominator in (4.16)/(4.18) for the product of two coefficients at the same $t$. Thus the exact term may use the frozen positive measure $dt/\pi$ with Bessel multipliers $\widetilde\phi(t)/4$, $\check\phi(t)/4$. By Drappeau (4.10)–(4.11) at $\kappa=0$ and [Pascadi (3.18)](https://arxiv.org/html/2404.04239v3#S3.SS3), these multipliers are fixed multiples of Pascadi's same-/opposite-sign Bessel transforms. No further $\cosh$ may be charged or silently dropped. The equality must be obtained with the **signed index**: in (4.18) the integrand contains $\overline{R^E_{\mathfrak d,\infty}(m,t)}R^E_{\mathfrak d,1}(-n,t)$, with the latter's opposite cusp-translation phase. The positive-index unbarred display of [Pascadi (3.27)](https://arxiv.org/html/2404.04239v3#S3.SS3) cannot just be copied to the translated cusp with the same $e(-\epsilon n/z)$ without this check. One may instead use $(\infty,T_1 W_z)$ directly, where the explicit geometric phase is absent; undoing the translation recovers the manuscript's phase exactly. This signed-normalization caution is not a failure of the bound.

## 3. Return at exactly the original dyadic scales

For an active stride write $L=Y/\nu\geq1/2$, and $B_{\nu,z,\mathrm{cop}}^2=\sum_{n\asymp L,(n,\mathfrak a)=1}|\beta(\epsilon'\nu n,z)|^2$. The holomorphic or continuous positive height-$T$ right norm after removing the stride is bounded in square by
$$
 (zLT)^{o(1)}(T^2+L/z)B_{\nu,z,\mathrm{cop}}^2.
$$
The matching left norm is bounded in square by $(zPT)^{o(1)}(T^2+P/z)P$, for the actual common interval and phase (possibly conjugated); $\mu(1)=\mu(\infty)=1/z$. This is [Drappeau Prop. 4.7, signed (4.25)](https://arxiv.org/html/1504.05549#S4.SS1) or [Pascadi Lemma H](https://arxiv.org/html/2404.04239v3#S3.SS4) in the preceding coefficient conventions. The weight $k-1$ versus the sieve cutoff $k$ changes only an absolute constant. Use the very same positive measure in both sides of Cauchy. At $T_*= \max(1,2Y_0)$ use the Bessel bound $(1+|\log Y_0|)/(1+Y_0)$; on $T\asymp 2^j T_*$ use $T^{-5/2}+Y_0 T^{-3}$ and the growth at most $2^{2j}$ in the product of cumulative norm bounds after square roots. The shells are summable even with fixed sufficiently small $\varepsilon$ in $(zLTP)^\varepsilon$. The scale $Y_0$ is the original $4\pi\sqrt{|\mathfrak a|PY}/(C\sqrt Z)$, polynomial in $x$ on the actual nonempty dyadics. The common $m$ interval and frequency remain independent of $z$, the original right coefficient remains independent of the spectral height, and the same Fourier-separation cost is unchanged.

After dividing out $D/C$ from the Poisson factor $D/c$, passing to the cusp modulus $c\sqrt z$ incurs $C\sqrt z$ on each level. The level Cauchy factor is $\sqrt Z$. Thus the squared dyadic regular bound for these two components has prefactor $C^2P/(1+Y_0)^2\asymp P_0$ (absolute factors only), times
$$
 x^\varepsilon\sum_{\nu}
 (Y/\nu+Z+T_0)(P+Z+T_0)B_{\nu,\mathrm{cop}}^2,\qquad
 P_0=\frac{PC^4Z}{|\mathfrak a|PY+C^2Z},\quad
 T_0=\frac{|\mathfrak a|PY}{C^2}.
$$
The number and Hecke factors of the active strides were absorbed in $x^\varepsilon$; $Y_0^2 Z$ is an absolute multiple of $T_0$. This is stronger than the H/E portion of the frozen regular polynomial (which allows the nonnegative multiplier $(|\mathfrak a|\nu)^{7/32}$ and unfiltered $B_\nu^2$). There is no exceptional holomorphic or continuous contribution. No theorem with an implicit fixed-residue constant was used.

**Status.** H/E local return is analytically paid with explicit same-coefficient and signed-measure binding. The prior Maaß result is unchanged. The arithmetic dispersion ledger and total principal/zero-frequency restoration were not reaudited in this slot, so the full original current-medium, Γ9–15, and F078 remain unlicensed by this note alone.
