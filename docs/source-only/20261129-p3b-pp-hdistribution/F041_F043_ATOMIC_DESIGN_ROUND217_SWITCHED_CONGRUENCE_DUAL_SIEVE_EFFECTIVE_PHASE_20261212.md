# R217 — switched-congruence dual additive sieve and effective-phase W4 signed sector

Baseline eb01dc87f475526a3fa6f6ea4a26f4b618a14f7a (R216), branch compared identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs unchanged. Use only elementary finite Fourier/orthogonality/divisor counting, the original R60 classical Kloosterman Weil input for A, and R61/R62 actual one-free rectangle/return and R210 small-shell bound for B. The spacing inequality in B is proved below, not a new external theorem. No new axiom, Lean production edit, compilation or acceptance.

## A. F041 actual signed effective phase gcd sector, including nontrivial unit masks

Use R216's original signed W4 K, beta(y,z) with nonzero signed y~Y,z~Z positive, fixed nonzero polynomial-size phase a, original masks (a,z)=1 and (bz,c)=1, bounded actual smooth psi(b/D)psi(c/C). For each original coefficient position and modulus c~C with (z,c)=1, put r=gcd(abs(a*y),c), m=c/r, A=(a*y)/r times inv(z) modulo m. Then (A,m)=1 when m>1, and original b phase is exactly e_m(A inv(b)). The b unit mask is still modulo c. Select the ORIGINAL signed terms with r>=R, R>=1, before any Cauchy; this selection depends on y,c but not b. It is a signed additive subcarrier, not a pair sector after Cauchy.

Let s be the squarefree product of primes of c absent from m. Expand the extra mask by sum_(j|s,j|b) mu(j), substitute b=j*u, with j unit mod m. For m>1 the periodic sequence 1_((u,m)=1)e_m(A inv(j)*inv(u)) has mean mu(m)/m. Its mean-zero interval sums are O(x^eps sqrt(m)) by the same finite Fourier completion and classical Weil proof as R216 B01 (full periods vanish, gcd factor is 1). For m=1 take sequence constant 1, zero centered term. The true smooth b weight psi(ju/D) has bounded sup and total variation uniformly in j by its original fixed compact support; partial summation preserves the centered estimate. The mean term at each nonempty j is O(D/(j*m)): since b positive in fixed dyadic support, j<=O(D), no additive floor is needed. Sum j at divisor subpower cost. Thus the original inner b sum is bounded by x^eps (D/m+sqrt(m)), including m=1. No removal of the original (z,c)=1 mask.

At each fixed nonzero y,z, r divides the fixed nonzero integer abs(a*y). For each genuine r>=R, the moduli are c=r*m~C, so m~C/r, at most O(C/r) such positive m (nonempty implies C/r bounded below by an absolute constant). Sum D/m over m at cost O(D), and sqrt(m) over m at cost O((C/r)^(3/2)). Sum r at selectable divisor loss. Then sum actual coefficient absolute values <=sqrt(L E), where L=#support(beta), E=sum|beta|^2. This yields
 |K_(gcd(abs(a*y),c)>=R)| <= x^eps [D+(C/R)^(3/2)] sqrt(L E).
At nominal D=x^.401955995,C=x^.598040000,S=x^.196084005,Y=Z=x^.392168010,H<=S, W*=x^1.392164005, L<=O(YZ), E<=x^eps HSY, take R=x^.20. The exponent is max(.401955995,1.5*(.59804-.20))+.784336020=1.381396020, strict W4 reserve .010767985 before the original square-root return and fixed phase/normalization losses. This is a genuine maximal-Y signed sector payment, even if gcd(a,c) itself is small. No assertion of large occupancy or of savings for the complement gcd(abs(a*y),c)<R, particularly primitive effective phase. Do not multiply this with estimates on a Cauchy pair moment. The actual short inverse large-determinant cancellation and strict self-energy margin on the generic complementary kernel remain open, as do S01–S08 bindings.

## B01. Exact original one-free congruence switch, all gcd(N,cn), and original mean correction

Use only the verified R61/R62 actual one-free rectangle
 E=sum_(q in actual shell) rho(q) sum_(n in I) a_n sum_(v in J) [1_(cnv=N mod q)-1_((cnv,q)=1)/phi(q)].
N positive even, q~Q>=1, q<=O(N^.6), original gcd(N,q)=1, |rho|<=1, c fixed actual positive Brun divisor N^o(1), n~X positive, pointwise |a_n|<=N^o(1), literal J=[v0,v1] positive integer interval. Retain the original actual dyadic free-scale B with v<=O(B), X B<=O(N) (not just X*#J<=O(N)); hence cnv<=N^(1+o(1)). Original rough-gap, owner, role/profile, Abel and return conditions unchanged. Empty J or support trivial. q=1 exact discrepancy zero.

Put m=cn, d=gcd(m,N), m'=m/d, N'=N/d. Partition actual n by d|N (subpower choices); at fixed d the map n->m' is injective and m'~cX/d. Original congruence is m v=N+t q with integer t. Since d|m,N and (q,N)=1, d|t, write t=d*t'. Then
 m' v=N'+t' q,  t' q=-N' mod m',  (N',m')=1.
The actual interval for t' is
 I_(n,q)={t' integer: m' v0-N' <= t' q <= m' v1-N'}.
Congruence and these inequalities are exactly equivalent to original integer v in J. On this actual interval |t'|<=N^(1+o(1))/(d Q). Use a common integer K>=1 bounding |t'| across the fixed-d block, K<=N^(1+o(1))/Q (fixed constants and c absorbed). Original q-unit m is equivalent to q-unit m' because primes of d divide N and q is unit N. For m'>1 the switched congruence forces both t' and q unit m'. Thus the actual switched signed deviation may use
 D_(m',t')(q)=1_(q=-N' inv(t') mod m') - 1_((q,m')=1)/phi(m')
summed over t' in I_(n,q) with (t',m')=1. This function vanishes on nonunit q mod m'. m'=1: at most one n per d, switched congruence unconditional, count integer t' in interval and compare Jlen/q at O(1) per q (q unit m because m|N). This pays the whole m'=1 signed contribution O(N^eps Q).

For m'>1, the switched principal term is 1_((q,m')=1)*#(t' in I_(n,q), (t',m')=1)/phi(m'). By elementary Mobius on the actual interval,
 #(units)/phi(m')=(#I_(n,q))/m'+O(tau(m')/phi(m'))
 =Jlen/q+O(1/q+1/m'+tau(m')/phi(m')).
Here the actual real length is m'*(v1-v0)/q, and #I differs by O(1); Jlen=v1-v0+1. The original primitive mean for q unit m is #(v in J:(v,q)=1)/phi(q)=Jlen/q+O(tau(q)/phi(q)). Both vanish for q nonunit m. Sum their difference absolutely over n,q with original bounded weights: at fixed d, sum over actual n 1/m'<=O(1) since m' is an injective positive dyadic integer carrier, and sum_q 1/q=O(1) on shell. Divisor/totient subpower bounds and number of d|N give O(N^eps (X+Q)). This is an exact comparison to original mean, not replacement by a uniform residue mean. No conjectural input.

## B02. Fourier decomposition by reduced conductor and elementary low-r payment

For m'>1 and unit t', finite Fourier gives
 D_(m',t')(q)= (1/m') sum_(r|m',r>1) sum_(b mod r unit)
 e(b*q/r) [ e_r(N'*b*inv(t'))-mu(r)/phi(r)].
To see this, Fourier coefficient of first indicator is e_r(N'*b*inv(t'))/m'; the normalized unit indicator coefficient is Ramanujan sum divided by m'*phi(m'). Reduction from units mod m' onto units mod r is surjective with equal fibre sizes, hence the latter coefficient is mu(r)/(m'*phi(r)). r=1 cancels exactly. Signed t' may be negative; all inverse statements use residues.

For fixed n,q,r, split the t' interval into residue classes modulo r. For each unit class j mod r, the number of t' in actual interval with t'=j mod r and (t',m')=1 is independent of j up to O(tau(m')): expand only extra primes s of m' not r, then count multiples of k|s in the given class, yielding common real length/r times sum_(k|s)mu(k)/k plus O(tau(s)). This works for signed intervals, and no zero t' can be a unit at r>1. The centered bracket sums to zero over unit j by inversion and Ramanujan. Thus its actual interval sum is O(r*tau(m')) for each b. Summing b and r|m' with r<R0 (R0>=1) bounds the original low-conductor piece per n,q by N^eps R0^2/m'. Sum actual n at fixed d via injective dyadic m', then q and d|N:
 |E_(r<R0)| <= N^eps Q R0^2.
This is a signed additive Fourier sector of the switched original deviation, not a Cauchy pair bound.

## B03. Separate moving exact product cutoffs with logarithmic absolute Fourier cost

For r>=R0 the actual t' interval varies with n,q. Split by sign of t' (t'=0 impossible for m'>1). Write u=abs(t') in [1,K]. The two interval boundaries become integer comparisons of u*q with n-dependent integers A, after reversing endpoints for negative t'. Express interval indicator as difference of two upper-threshold indicators 1_(u*q<=A). For A<=0 the indicator is zero. For A>=1 compare log(u)+log(q)-log(A+1/2) with 0; the half-integer boundary makes the comparison exact for positive integers. All q,u,A+1/2 are polynomially bounded, with positive lower bounds, so all actual log arguments lie in [-T/2,T/2] for T=O(log(2N)), and their distance from 0 is >=N^(-C0) for a fixed C0. Choose a periodic continuous piecewise linear function of period 2T, exactly 1 on the negative side of the actual range outside a transition of width delta=N^(-C0-2), exactly 0 on the positive side outside it, with the other transition outside the actual range. Its Fourier coefficients have absolute sum O(log(2N)): bounded variation gives O(1/|k|), integration by parts on its piecewise constant derivative gives O(T/(delta*k^2)), and the constant coefficient is O(1). Absolute convergence and the plateau property give the exact indicator on the actual integer products. Thus each cutoff is a superposition of separated weights u^(i omega), q^(i omega), (A+1/2)^(-i omega), total absolute coefficient cost O(log N). All weights have modulus 1 and any A>0 restriction is n-dependent only. No derivative loss in omega, and no approximation or unverified interval replacement. We may bound the separated sum uniformly for arbitrary unit-modulus twists, then use absolute convergence and triangle inequality. Both signs and both endpoints cost fixed factors.

## B04. Actual dual conductor coefficient norm and self-contained spacing sieve

After B03, fix d|N, a sign, one twist and dyadic r~R>=1. Write M0=cX/d for the dyadic scale of m'. The switched Fourier coefficient at reduced b/r is a sum over actual m' divisible by r of a'_m'/m' times
 U_(m',r,b)=sum_(1<=u<=K,(u,m')=1) w_u [e_r(plus/minus N'*b*inv(u))-mu(r)/phi(r)],
where |a'_m'|<=N^o(1) includes original a_n, n-only cutoff and twist, and |w_u|<=1. The q-only twist is absorbed into actual rho(q), retaining |rho|<=1. Allow empty supports. Since N' is unit mod r, inversion permutes unit residues; group u by residues mod r. Each residue has O(1+K/r) u. Orthogonality over all b mod r bounds the squared first Fourier sums by O(r K(1+K/r)); positive restriction to primitive b cannot enlarge it. The constant subtraction term contributes at most K^2/phi(r)<=K^2, already covered. Hence sum_(b unit r)|U|^2<=O(K(r+K)).

For fixed r there are O(M0/R) actual m'~M0 multiples of r in a nonempty block. Cauchy over these m' at fixed b/r, then sum b and r, using m'~M0, O(M0) total actual m', and at most N^eps divisor choices r per m', gives
 sum_(r~R,b unit)|A_(b/r)|^2 <= N^eps (M0/R)*M0*K(R+K)/M0^2
 =N^eps K(1+K/R).
This retains genuine grouped rational coefficients rather than treating different occurrences as distinct frequencies. No independence of signs is assumed.

For completeness, prove the required elementary additive spacing inequality. The distinct reduced fractions b/r with r~R have circular separation >=c0/R^2 (difference numerator is a nonzero integer, including the circular wrap). For a consecutive integer interval q of length O(Q), expand the squared trigonometric sum; off-diagonal geometric kernel <=min(O(Q),O(1/||b/r-b'/r'||)). From spacing, at most O(1) frequencies at each distance bin of width c0/R^2, so each absolute row sum is O(Q+R^2 log(2R)). Use 2|A_i A_j|<=|A_i|^2+|A_j|^2 to bound the expanded square by that row sum times sum|A|^2. This is a self-contained elementary large-sieve-type estimate, not an added external theorem. The actual q subset is enlarged only in this positive square; original weights stay in outer Cauchy, costing sqrt(O(Q)) since |rho|<=1. Therefore for each separated twist, and after restoring B03's log cost, d|N and signs,
 |E_(r~R)| <= N^eps sqrt(Q*(Q+R^2)*K*(1+K/R)).
All actual q and rho are unchanged. K<=N^(1+o(1))/Q and R<=O(cX/d)<=N^o(1) X. No sparsity premise on original physical weights, n support or t' residue classes.

## B05. Full local one-free gate for every strict X<N^(1/2) power scale

Fix 0<delta<=.1 and actual X<=O(N^(.5-delta)), Q<=O(N^.6). For Q<=N^.5 use R210 full sharp interval bound, W<=O(Q), E_a<=N^eps X,L<=O(X), L Jlen<=O(N). Exponents are <=.75 and 1-delta/2. For Q>N^.5 choose R0=N^delta. B02 low-conductor exponent <=.6+2delta<=.8. For r>=R0 split into O(log N) dyadic shells. B04 squared envelope is bounded by N^eps times the sum of
 Q^2 K <= N^(1.6+o(1)),
 Q^2 K^2/R <= N^(2-delta+o(1)),
 Q R^2 K <= N^(2-2delta+o(1)),
 Q R K^2 <= N^(2-delta+o(1)),
where the final uses Q>N^.5, R<=N^o(1) X. Fixed dyadic endpoint constants harmless. Taking square roots and summing genuine dyadic shells, signs, d|N, separated weights, and restoring B01 mean comparison gives
 |E| <= N^(1-delta/2+eps).
This is a full signed original rectangle estimate, including dense rho, dense short coefficient support and primitive original harmonics, uniformly in original N, for any fixed strict short-scale power margin delta (with selectable eps). For X<=N^.48 take delta=.02, giving N^(.99+eps) at all Q<=N^.6; compared to R214/R215/R216 this does not require harmonic gcd, effective pair gcd or short-support power sparsity. It uses the original actual v upper support and all actual one-free identity prerequisites. Restore fixed original rough-gap/Brun/Abel/owner losses only when those original conditions hold; a power reserve pays the required fixed log saving. No claim about non-one-free consumers or actual row coverage.

At X~N^.5 the largest dual conductor term N*R^2 reaches N^2 before square root, and Q R K^2 can also reach N^2 at Q~N^.5. The new estimate alone gives no strict power saving at the exact endpoint. This is an upper-envelope limitation, not a proof that the true signed sum has no saving. No assertion of full raw hTail or exhaustive remaining Full87 rank. Further proof must supply endpoint cancellation or verify a strict short-scale margin on each actual remaining original consumer.

## Terminal

A pays a genuine maximal-Y signed W4 large-effective-phase-gcd sector with .010767985 W4 reserve; generic primitive effective phase and original short inverse large determinant cancellation remain open. B proves a new original congruence-switch full one-free gate X<=N^(.5-delta) for any fixed 0<delta<=.1 and Q<=N^.6 with arbitrary original bounded dense weights, actual full short support and exact unit mean. Elementary Fourier separation and spacing argument proved in this note, no new external theorem. Exact endpoint X~N^.5 and nonverified one-free/exhaustive consumers remain open. No new S01–S08 binding or full raw hTail, no new complete rank. Full87 paid ranks unchanged 27408/32768; construction_ready=false. No new axiom, production Lean edits, compilation, kernel replay or formula acceptance. A/C/G19 untouched.
