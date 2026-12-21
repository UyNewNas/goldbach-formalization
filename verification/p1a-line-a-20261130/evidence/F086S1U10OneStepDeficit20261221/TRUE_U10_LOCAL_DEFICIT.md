# F086/S1: original U10 four-mark one-step deficit on the adopted mask

**Source-mathematical increment, not whole F086, F082, or S1 closure.** For a fixed positive rational subbox $D$ of the genuine original U10 summation, the actual prime count is at most $(1-g)M_D H_N$ in limsup, with $g=1/4000000$ and $M_D=4\int_D dx\,dy\,dz\,dw/(xyzwL_0)>5\cdot10^{-18}$. This gives a strict raw joint-ledger credit $gM_D>1.25\cdot10^{-24}$ relative to the same local **plain** ordinary upper, without invoking either H248 or h248. It is not stackable with an independently proved stronger H248 price on the same subbox. It does not establish the whole remaining joint lower bound or the strict $q_4$ threshold. No Lean, M4, old-grid replay, or typed receipt.

## 1. Original carrier and fixed strict mark geometry

Use the literal [U10/U11 counts and adopted deletion, argument.tex L425–438 and L507–520](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L425-L438), [same actual arithmetic mean L553–572](https://github.com/UyNewNas/goldbach-formalization/blob/3eb95ab77307524d718ac1028600e098b04ad84f/ImbalancedChen/CurrentChenMeanLedger.lean#L553-L572), and [ordinary/switch options L425–442](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex#L425-L442). In decreasing exponents $(x,y,z,w)$ (actual marks $p_4,p_3,p_2,p_1$), let $D$ be the box with radius $10^{-6}$ in each coordinate about $(8344,8343,8342,8341)/10^5$. It lies strictly in $a<w<z<y<x<h$, so it is U10: the adopted P1E0E1 mask is unchanged and does not delete or reassign any of these rows. The four marks have unit nonnegative weights. Restrict additive primes to $(p,N)=1$ as in the original; $B=p_1p_2p_3p_4\mid N-p$ then forces $(B,N)=1$. This is not a new arithmetic filtering of the adopted mask.

Select slots $\{x,y\}$, let $b=x+y$, $S=x+y+z+w$, $c=v(b)=(1+b)/2$ on $D$, and $L_0=c-S$. The full and selected-complement squares in [coefficient appendix L22–44](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex#L22-L44) are all $<.418$ there. The second and third selected capacity planes lie strictly above $c$ (including the formerly dominated middle plane); the cap is $<153/256$. For example common physical $\lambda=.583430$ and auxiliary $\ell=.583432$ work on all of $D$, since $\min_D c=.583434$. For limiting comparison let the finite subboxes of $D$ use fixed pre-$N$ common $Q_i=N^{\lambda_i}$, with $.583430\le\lambda_i<\ell_i<\inf_{D_i}c$ and $\lambda_i$ tending uniformly to their local $c$. Each such finite choice has the positive reserve needed for the original admission and a single sufficiently small common beta for its ordinary coefficients. This can be chosen within the 7adeb6ef original beta range; an arbitrary previously fixed beta outside the new common reserve is not assumed reusable. No branch or coefficient is chosen after the primes, the discrepancy, or $N$ are observed.

For each such physical box put $L=\lambda_i-S$, $\alpha=(1-S)/L$, $s=2.9945$, $s_0=3.002$, $\chi=.083404$. The exact uniform strict conditions already hold at the more demanding nominal $L=L_0$:
$$
 s-\max_D(L_0/w)=20167/55606000,\quad
 \chi-\max_D(L_0/s)=7639/1497250000,\quad
 \alpha>13/5,\quad \chi<\min_D w.
$$
They hold throughout $L\in[.583430-S,L_0]$ and $L/s<\chi<L/2$ in that interval. The true U10 condition $P^-(r)\ge p_2=N^z$ implies the weakened comparison $P^-(r)\ge N^{L/s}$. The corresponding count is denoted $C_s$. The original true scoped U10 count is $C_D(N)$ and is at most the sum of the $C_s$ on this fixed partition.

## 2. Pointwise orientation and two ordinary licensed queries

On any ordinary parent state with $B$ fixed define $a_0=1/s_0$, $a_1=1/s$. For quotient $r$, let $k$ count primes in the physical window $[N^{La_0},N^{La_1})$. If $r$ is squarefree and rough at the smaller cutoff, the upper anchor contributes $1$, its marked singleton term contributes $k$, and the positive ordered triple term with quotient rough at its middle prime contributes $(k-2)_+$: the first two chosen primes must be the two least primes of $r$ in the window. If $r$ fails the smaller rough cutoff, all displayed terms vanish. Thus
$$
 \mathbf1_{P^-(r)\ge N^{L/s}}
 \ \le\ \mathbf1_{P^-(r)\ge N^{L/s_0}}
 -\tfrac12 \sum_{q} Q_q(N^{L/s_0};r)
 +\tfrac12 \sum_{q_1<q_2<q_3}Q_{q_1q_2q_3}(q_2;r).
$$
The case values on the right are $1,1/2,0$ for $k=0,1,k\ge2$. This reproduces the exact sign and middle-prime cutoff of [the one-step construction, sieve appendix L535–561](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L535-L561). All contributing prime factors are at least $N^{.08}$, so squareful removal costs $O(N^{.92})=o(H_N)$ by summing $N/q^2$, with bounded label multiplicities. It is not a restriction of the original counts at main scale.

Use [d0951dd sharp PP for each fixed admitted upper or lower marked singleton](https://github.com/UyNewNas/goldbach-formalization/commit/d0951dd21c522164c13952c8660e8b6f5bd245e2) and the original ordinary Rosser density on **each own actual signed coefficient**, rather than reading H from the ALL16 ordinary density. The upper anchor at $s_0$ is legal with the same $B,Q_i,\chi$; it gives $A_+(s_0)$ in its own normalizing units. For the subtracted singleton child $q=N^{Lu}$, the old selected slots remain in the inherited order, $2u<1$ is strict, and $L'=L(1-u)$, $Q_i$ unchanged. The physical child cutoff remains $N^{L/s_0}$, with ratio $s_0(1-u)$. Keep only a fixed compact interior $a_0<u<1-2/s_0$ for the lower estimate, so the child cutoff is strictly below its appended least mark, and $s_0(1-u)>2$. The omitted actual singleton terms are nonnegative and have the correct sign to be dropped already at this step. Subdivide further before $N$ so each upper anchor uses a weak lower constant cutoff and each lower child uses a weak higher constant cutoff, remaining strictly admitted; then tend to the original cutoffs after the $N$ limit. The two lost endpoint collars vanish in the continuous density integral. This avoids treating an equality chart as admitted or applying an arbitrary-log error to the difference of two sharp cutoffs.

The positive marked normalizer is exactly [sieve appendix L494–534](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L494-L534),
$$
 \Theta_{Q_i}=4\mathrm{li}(N)\sum_{B\in D_i}
       \frac{C_{BN}}{\varphi(B)\log(Q_i/B)}.
$$
For an actual legal child the weight ratio is precisely $1/[(q-2)(1-u)]$. Reciprocal-prime Mertens at fixed positive powers therefore gives $du/[u(1-u)]$. For the four root marks $C_{BN}/(C_N\varphi(B))=\prod_{p\mid B}1/(p-2)$, with relative $1+O(N^{-a})$ vs $1/B$. Deleting odd marked divisors of $N$ costs $O_a(N^{-a})$ in marked mass: there are at most $1/a$ distinct prime divisors of $N$ with exponent $\ge a$. The mark 2 cannot occur. Hence $\Theta_{Q_i}/H_N\to4\int_{D_i}dx\,dy\,dz\,dw/(xyzwL)$, including the original factor four. All limit comparisons use absolute $H_N$ errors, not uniform relative error for a family of vanishing mass.

## 3. Pay this actual switched triple, with its own signed below-half majorant

Its positive source is exactly $m=Bq_1q_2q_3r\le N$, $N^{L/s_0}\le q_1<q_2<q_3<N^{L/s}$ and $P^-(r)\ge q_2$. Its unsifted profile has normalized Buchstab factor
$$
 I(s,s_0,\alpha)=
 \int_{1/s_0<u_1<u_2<u_3<1/s}
 \omega\big((\alpha-u_1-u_2-u_3)/u_2\big)
 \frac{du_1\,du_2\,du_3}{u_1u_2^2u_3}.
$$
This is the original label factor with no permutation. Here $\alpha>13/5$, $u_j<1/s$, so the rough argument is in a fixed compact subset of $(1,\infty)$, $\omega\le1$, and the unit quotient is separately negligible: $S+3L/s<1-.416$ throughout $D$. The uniform rough-count asymptotic and reciprocal-prime summation before primality yield limiting unsifted mass $N/\log N$ times $\int_D I(s,s_0,\alpha)\,dx\,dy\,dz\,dw/(xyzwL)$; equivalently its factor is $I/4$ relative to $\Theta_Q$ after converting $C_N/\log N$. The unit case bound uses fixed occurrence multiplicity, not an assertion it is empty.

For this exact positive switch, isolate one true original largest marked prime $p_4$ with exponent $x$. The complementary weight counts actual remaining ordered marks, the three window primes and the rough quotient, hence is bounded by a fixed integer multiplicity (all specified factors have a fixed positive exponent). Decouple only the geometric endpoint inequalities by finite positive outer boxes, with the real rough condition kept on the complement. The walls are proper affine in log variables after using $L=\lambda_i-S$, with bounded reciprocal-prime density; their excess tends to zero after $N$. Trim $m<N^{1-\kappa}$ at $O(N^{1-\kappa})$ count and take $\kappa=1/200$. For $P\le p_4<(1+\eta)P$ and complementary product $v$, use the independently bounded window $N^{1-\kappa}/((1+\eta)P)\le v\le N/P$ then full dyadic rectangles. This covers every remaining true row and enlarges the product ceiling to at most $(1+\eta)N$, with nonnegative upper majorant and small mass cost. Each rectangle has scale $PV\gg N^{.995}$, and both lengths are fixed positive powers. The genuine prime indicator on the first axis supplies auxiliary coprimality Siegel–Walfisz: subtract the two interval endpoints, omit the $O(\log N)$ target divisors, and the at most $\tau(e)$ primes of the auxiliary integer $e$; normalized log-scale form follows by a larger log exponent or the trivial small-support bound. The other axis is divisor-bounded.

Apply the below-half bilinear [BFI Theorem 0(b)](https://doi.org/10.1007/BF02399204) as already derived for full rectangles in [1fc7d5d](https://github.com/UyNewNas/goldbach-formalization/commit/1fc7d5d8bd59806abfc3f13bb50389c99efc313f) and used on a different original product in [23a7d7b](https://github.com/UyNewNas/goldbach-formalization/commit/23a7d7bc1fa97ae6995dc3059dd2c13bfa95d554). The complete centered progression is for the product $m$, with primitive residue $N$ handled by the maximum over residues, not averaging over centers, and with actual modulus $d\le N^{49/100}$. This is inside the below-half logarithmic range on every box. The complete rectangle at scale $PV$ includes $m\le4PV$; this does not alter the BFI scale or impose a sharp product cutoff. The finitely many geometrical and $O_\eta(\log^2N)$ size boxes are paid by choosing the local log exponent larger.

Use the actual **switch-only** ordinary upper Rosser coefficient at modulus $N^{49/100}$, cutoff $N^{49/200}$, with the original deletion of sieve primes dividing $N$. Its divisor majorant is nonnegative even on the positive outer collar, and it majorizes all original true prime complements except primes below the cutoff, a separate $O(N^{49/200})$ loss. The BFI error is multiplied by this **same** one-bounded signed coefficient; the main sieve density is exactly its own ordinary $A_+(2)=1$ with coefficient $K_{\rm sw}=400/49<20$ in the original $C_N/\log N$ units. The exact-coprime mean differs from the total-mass version by $o(H_N)$, since for every supported prime factor $t\gg N^{.08}$ the excluded reciprocal-totient mass is $O(\log N/(t-1))$, and the number of factors is bounded. No density from the S1 upper-ramp rho or the ALL16 coefficient is grafted here; the ordinary Q and beta are unchanged. Taking the outer precisions to zero after the $N$ limit gives the contribution to the one-step upper bound at most $20 I/8$ in $\Theta_Q$ units, including the pointwise half factor. This loose estimate is valid only as the **new local one-step fee**, not the sharper frozen global F086 switch price.

## 4. Exact strict difference and no double counting

On the compact interval involved, $A_+(s)=1$, $A_-(y)=\log(y-1)$ for $2\le y\le s_0-1$, and $A_+(s_0)-1=\int_2^{s_0-1}A_-(y)\,dy/y$ by the ordinary delay equation. In the signed singleton contribution use $y=s_0(1-u)$. Because $s_0(1-1/s)=5987489/2994500<2$, its full lower-kernel support is $[2,s_0-1]$ after the admitted collars tend to zero. Write $\delta=s_0-3=1/500$. Its gain after the ordinary anchor loss, *before* the triple fee, is at least
$$
 \int_2^{2+\delta}\frac{\log(y-1)}y
      \left(\frac{s_0}{2(s_0-y)}-1\right)dy
 \ \ge\ \frac{(49/100)\delta^2}{2(1+\delta)(2+\delta)}
 \ =\ \frac7{14328600}.
$$
Use $\log(1+t)\ge t/(1+t)$ and the parenthesis $>49/100$. Independently,
$$
 I\ \le\ \frac{s_0^5(1/s-1/s_0)^3}{6}
   =\frac{20277009}{859256706676000}.
$$
The right-hand gain minus $20I/8$ is $>1/4000000$ by cross multiplication. Finite product/ordinary-box errors may be taken as arbitrarily small absolute $H_N$ errors. Freeze each finite precision before $N$ and apply the fixed actual count inequality, then send precision to zero and let the physical subbox levels $\lambda_i$ tend uniformly to $c$. This retains the strict improvement at the **same nominal** plain $L_0$; the initially displayed cap-buffer example alone, without this limiting step, would not justify that comparison.

Thus the actual $C_D$ has $\limsup C_D/H_N\le(1-g)M_D$. Bounding all denominators by $x_{\max}=.083441$ for each mark and $L_{0,\max}=.249738$, the box gives
$$
 M_D\ \ge\ \frac{4(2\cdot10^{-6})^4}{(.083441)^4(.249738)}
   =\frac{32000000}{6053027329548653317016709}>5\cdot10^{-18}.
$$
These were checked with exact rational arithmetic for the 16 corners and scalar inequalities, not a grid replay. The ordinary candidate at the same selected slots is an eligible local plain price; the local frozen switched kernel is even larger (the original $\omega\ge 11/20$ here gives $>44$ vs $4/L_0<17$). This does not claim that the original *enhanced* H248 table or old 48/96-cell priority already certified a larger actual gain here. Compare bounds on the identical subdomain and take the smaller once; never subtract a subbox contribution from an aggregate certificate without the corresponding disjoint partition and coverage.

Let $J_{\rm rest}(N)$ denote the genuine same-mask U6 minus U11 minus U10 **outside this one original U10 subbox**. Then $J_N(E)=J_{\rm rest}(N)-C_D(N)$ exactly; if a lower $j_{\rm rest}$ is separately paid, the new bound is $j_{\rm rest}-(1-g)M_D$. This is one independent localized increase over a plain bound and not numerically close to the global deficit. The rest of the true joint signed lower ledger, the use of any archived H248 price, and $j_{\rm rest}-(1-g)M_D>4q_4-a_0$ have not been proved. The remaining cut is still the same real signed $J$ plus separately needed $a_0$, not more finite numeric verification. In particular F086 and S1 stay OPEN.


**Scale checkpoint.** The same corner bounds also give $M_D<5.4\cdot10^{-18}$, so the credit assigned by this conservative result is between $1.25\cdot10^{-24}$ and $1.35\cdot10^{-24}$. For comparison, using the other *still conditional* archived full unpaired prices in [43cef36](https://github.com/UyNewNas/goldbach-formalization/commit/43cef36cc1dc7b63b5f7c79403838e62aae37717), the required **whole** signed $J/H_N$ is greater than about $2.2949063$, not an incremental deficit of that size. The actual remaining shortfall is unknown until the other signed suppliers are paid; the assigned local gain is about 24 orders of magnitude smaller than that illustrative total. A wider positive-measure transfer is only a candidate and would need a new disjoint actual coverage and a quantitative global budget; no credit toward the archived enhanced H248 or global joint threshold is asserted.
