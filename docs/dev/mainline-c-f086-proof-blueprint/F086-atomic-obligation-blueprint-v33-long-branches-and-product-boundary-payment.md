# F086 V33 — exact-mean long branches and product-boundary payment

Baseline V32 44baf1ce8e389e7ee2e385d5a6903a6a67222947. DESIGN ONLY. No Lean code/build, no numeric replay. S1 E=false, original negative domain, K0, Seed/H248/n48/B48 unchanged. Frozen paper b09e5791235ea2249ebc100db9d728251b276efa, distribution-prime-product-completion-20261010.txt §§6–10. This supplies long-branch derivations and one local positive-count boundary reduction; it does not prove F041 or license all sharp switched sources. Classical Poisson and composite Weil input must be identified in the ORIGINAL external ledger; not a new axiom.

## 1. Uniform one-long and two-long smooth cores

For q>=1, gcd(a,q)=1, short label m, define discrepancy of weighted long variables as congruence count minus EXACT coprime mean /phi(q). If gcd(m,q)>1 both terms vanish. For q=1 discrepancy identically zero. Otherwise set b=a*m^-1 mod q. Profiles f,g compactly supported C² on [1/2,5/2]; N1(f)=||f||_1+||f'||_1 and N2(f)=||f||_1+||f''||_1.

One long: for any U>0, period h=q/U, comparing each rectangle integral to its value at a grid point by FTC gives
 |sum_(n=b mod q) f(n/U) - (U/q)int f| <= ||f'||_1.
This holds for complex f by triangle on the integrated difference, with no U>=q restriction. Exact finite Mobius inversion on gcd(n,q)=1 gives sum_d|q mu(d) sum_j f(dj/U), so main U*phi(q)/q*int f and error <=tau(q)||f'||_1. Thus |Delta_q|<=N1(f)*(1+tau(q)/phi(q)). No moving residue condition beyond primitivity. Same proof for U/d with d any positive divisor. No absolute discrepancy assumption.

Two long: periodize f(n/U) modulo q. Original Poisson formula (or Fourier series of periodic C² function) yields residue class sum (U/q)*sum_j fhat(jU/q)e(jr/q). Analogous g. Series absolutely converges by two integrations by parts, |fhat(t)|<=C N2(f)(1+|t|)^-2, and likewise g. Congruence with units r,s satisfying rs=b gives sum over r unit s=b*r^-1. Exact mean has independently unit r,s, divided by phi(q). Thus double sum kernel
 K(j,k)=S(j,bk;q)-c_q(j)c_q(k)/phi(q)
(the equivalent source convention S(bj,k;q) follows by changing unit variable).
If j=0 or k=0, primitive b and Ramanujan identities give K=0, INCLUDING nonzero axis frequencies. Do not estimate axes separately as an error.

For j,k nonzero use original composite Weil
 |S(j,bk;q)|<=tau(q)*sqrt(q)*gcd(j,k,q)^(1/2).
Let H1=q/U,H2=q/V. For d>=1,
 sum_(j!=0,d|j)(1+|j|/H)^-2 <=2H/d
by monotone integral test, valid H>0. Expand gcd^1/2 <=sum_(d|j,k,q)d^1/2. Weighted Kloosterman contribution is <=4H1H2*tau(q)*sqrt(q)*sum_(d|q)d^-3/2 <=C H1H2*tau(q)*sqrt(q). Ramanujan |c_q(j)|<=gcd(j,q)=sum_(d|j,q)phi(d); hence weighted single sum <=2H*sum_(d|q)phi(d)/d<=2H*tau(q). Product divided by phi(q). Multiply by UV/q²; H1H2 cancels EXACTLY. Obtain
 |Delta_q|<=C N2(f)N2(g)*(sqrt(q)*tau(q)+tau(q)^2/phi(q)).
This is uniform in all primitive b, U,V>0; no size condition on a, including product=a. It is not the F041 spectral estimate.

## 2. Fixed divisor moment sums without growing orders

For fixed integer J>=0, tau(n)^J<=d_(2^J)(n). Local combinatorial proof: J divisors of p^a correspond to J exponents in [0,a]; for each of a labelled levels i record subset of the J exponents >=i. Counts of the 2^J subsets sum to a and recover each exponent by summing counts over subsets containing its index. Injection into weak compositions of a yields local inequality, then multiplicativity. For J=0 d_1=1. Induct on rank r: sum_(n<=D)d_r(n)<=D(1+log D)^(r-1) from V30 ordered product lemma; sum d_r(n)/n<= (1+log D)^r by independent harmonic factors. From V31 CP01/02 q/phi(q)<=e(1+log D), so for fixed J,
 sum_(q<=D)tau(q)^J/phi(q)<=e(1+log D)^(2^J+1).
Also sum tau(q)^J sqrt(q)<=D^(3/2)*(1+log D)^(2^J-1). Thus with |rho(q)|<=tau(q)^J log^B x and sum|alpha_m|<=M log^B x, summing the smooth cores gives P3 bounds M D log^C x and M D^(3/2) log^C x, for fixed C determined by J,B and profile norms. No dependence of moment order on the growing Brun depth h. Bound q=1 exactly zero.

## 3. Rough variables, exact mean and sharp individual endpoints

Use V32 U_z,L_z,G_z,r_z and y=z^(h+1)=x^o(1), epsilon_x superlog small. For nonnegative F, write exact coprime sum with U_z as sum over d<=y with gcd(d,q)=1 of lambda+(d) times coprime sum F(dn/U). Use §1 one-long Mobius count on the latter, obtaining
 S_U(F)= (U phi(q)/q)(int F) A_q + O(y tau(q) N1(F)),
 S_G(F)= (U phi(q)/q)(int F) g_q + O(y tau(q) N1(F)).
Both actual sums nonnegative; 0<=A_q<=2, 0<=g_q<=epsilon_x. This does NOT replace mean with unrestricted Euler density; mean remains exact.

For two factors, 0<=U1 U2-r1 r2<=B=G1 U2+U1 G2 follows by writing (U1-r1)U2+r1(U2-r2), using r1<=U1. Complex profiles need nonnegative smooth F>=|f|, G>=|g|; take fixed enlarged cutoff times the sup norm (or explicit original smooth majorants). No order on complex weights. If C_q,M_q are positive counting and exact mean operators, triangle yields
 |Delta_q(alpha f g r1 r2)-Delta_q(alpha f g U1 U2)|
 <= C_q(|alpha| F G B)+M_q(|alpha| F G B)
 <= |Delta_q(|alpha| F G B)|+2 M_q(|alpha| F G B).
Expand B and U1 U2 into at most O(y²) divisor pairs of one-bounded coefficients. Each fixed pair changes U,V to U/d1,V/d2 and short residue to m*d1*d2; if not coprime to q discrepancy vanishes. Sum over original m with same L1 mass. §2 yields O(M y² D^(3/2) log^C x). For the mean, dropping coprimality of m for nonnegative upper is safe; each product S_G*S_U /phi(q) bounded via previous display by log^C x times
 UV epsilon_x/phi(q) + (U+V)y tau(q)/phi(q) + y² tau(q)^2/phi(q),
since phi(q)/q<=1 and epsilon_x<=1. Sum q using §2. Hence
 E2long <= C log^C x [MUV epsilon_x + M(U+V)y + M y² + M y² D^(3/2)].
One long: |U_z-r_z|<=G_z and same triangle, at most O(y) divisors and exact S_G/phi mean. Obtain
 E1long <= C log^C x [MU epsilon_x + M y + M y D].
All constants uniform in residue and admitted profiles. No tau(0) needed, no shifted moments for long branch boundary. With x~MUV or MU, min(U,V)>=x^nu, D<=x^Theta_loc, positive margins 20zeta+Theta_loc<1 and 40zeta+1.5Theta_loc<1, each y term power-small (choose exponent for y less than one fourth of minimum margin). Gap beats all fixed log powers. These prove O_A(x/log^A x) for each long branch, given actual support licences and classical Poisson/Weil inputs.

Sharp individual interval I subset [U,2U]: use fixed smooth step s(t) equal 0 at t<=0 and 1 at t>=1, 0<=s<=1; if normalized endpoints a,b and b-a>=2delta choose h_I(t)=s((t-a)/delta)*s((b-t)/delta), otherwise h_I=0. Choose fixed compact nonnegative bump equal1 on [-2,2], supported [-3,3]; sum translates scaled by delta at endpoints (for short interval one enlarged bump). Dominates |1_I-h_I| INCLUDING exact endpoints. Integral O(delta), first derivative L1 O(1), second derivative L1 O(delta^-1) (looser O(delta^-2) sufficient). Support near [1,2], inside [1/2,5/2] for delta small. Multiply by profile or its nonnegative sup envelope, fixed log norms. For two intervals telescope product error and use nonnegative strip envelopes. Apply ALREADY PROVED rough smooth estimate to strip weights, then exact mean bound S_U as above with integral O(delta). Count <=mean+absolute discrepancy. Sum mean <=log^C0 x [x delta +M(U+V)y+My²] (one long x delta+My). C0 for MAIN delta term depends on fixed sup/divisor norms, NOT on delta derivative loss; derivative norms only multiply power error. Choose delta=log^-B x, B>A+C0+2, then request actual long bound with these fixed profile norms. No circular dependence B on derivative-loss exponent. Restoring intervals preserves original endpoints, no expanding sharp coupled PP domains.

## 4. Actual switched source: separate product wall from other walls

Source P5ZU1011OriginalFallbackPositive.lean a555dac2cb58eec86ad28cda870ae371141caae5: cofactors N t = roughNumbers(N/fullPrefix t, t.1.2) filtered fullPrefix*t r<N, exact rankWeight and rank_product_sum; rank<=11 and p>=N^(417/5000). WSeed source P5U6ManuscriptSwitchedProduct.lean ea944e4245ddc94b286b77f7a70137b82e670c67: switchWord ordered labels plus primeFactorsList, positive floor a/(227/50). These rank-support theorems do not themselves establish geometric PP admission.

CRITICAL: wall log_N(product)=1 is not an ordinary small harmonic wall for full unnormalized product mass. Most source products may lie within any fixed log-exponent width of 1. Do not use V28 old-prefix reciprocal-prime strip lemma directly on all slots of this wall.

For original positive marked cofactor count, fix a chart with actual prefix B, rough cutoff>=N^eta and X=N/B>=N^ell. Choose fixed 0<delta<1/2, and restrict product near upper boundary: (1-delta)N<Br<N. Then r lies in interval ((1-delta)X,X) of length delta X. V28's SAME elementary two-linear-form sieve works in this interval: each CRT residue count differs from delta X*g(d) by <=nu(d), so the exact quadratic weight gives delta X/G+R^6 (not delta times previous whole-interval error). All choices c,R,y and G lower independent of delta; small prime complement P<=y paid globally exactly V28 via factorization of N-P. Thus per prefix
 count(P>y, boundary)<=C delta C_N X/log²N + R^6.
For any fixed delta choose N large enough to absorb R^6 <=delta C_N X/log²N uniformly using X>=N^ell. Sum original bounded marked weights and use reciprocal prime sums <=C_eta^k eventually (each slot in fixed positive range, rank fixed). Therefore
 limsup boundary count/H_N <= C_chart delta.
Similarly unsifted cofactor mass on this relative product strip is o as delta→0: use the same finite Selberg argument with ONE linear form r only, local nu(p)=1, Euler Z>=log y, G>=Z/2 by factorial expectation, remainder R^6. Then #rough r <=C delta X/log N+R^6, hence (log N/N)*boundary mass=O(delta) eventually. Units handled by literal r=1, small complement as above; no use of density K0 in coarse bound. This permits an inner smooth cutoff in product/N, zero near 1 and one below 1-2delta, on each such original chart, preserving sharp integral limit by letting delta→0 AFTER N. Smooth cutoff's mixed Euler derivatives bounded by fixed powers of delta^-1 on local charts, admissible profile constants for fixed delta. Does not prove arbitrary PP for the discarded sharp boundary. Lower product trim near N^(1-kappa0) paid by V31; do not use this relative-wall argument for it.

For repeated primes in labelled product m<N, at least one p>=N^eta with p²|m. There are <=N/(ceil N^eta-1) such m by integer union bound; fixed rank multiplicity<=tau(m)^k=O_eps(N^eps), so their actual prime-complement count <=O(N^(1-eta/2)) (weights bounded), and unsifted mass same; normalize respectively H_N and N/log N. This pays equality diagonals of distinct sorted cofactor slots without inventing a squarefree requirement; if structural repeated-prime family contributes a different weight/scale, recheck hypotheses. All finite occurrences retained before this payment. Remaining original prefix/gate walls: V28 only where residual floor and old-prefix strip geometry established. General sharp cofactor coordinate inequalities require explicit admission or actual strip count/mass proof; cannot assume null in harmonic volume implies negligible at N/log N scale. F086 sharp positive switched family still needs full geometry/compiler licence, including source arithmetic masks (S1 E=false eliminates only that mask).

## 5. Fixed atomic construction order

| ID | Direct inputs | Single output |
|---|---|---|
| LB01 | FTC, progression grid | one-long smooth discrepancy |
| LB02 | finite Mobius sum | exact coprime mean |
| LB03 | original Poisson/Fourier inversion, C² | double periodization |
| LB04 | primitive residue, Ramanujan sums | exact axes cancellation |
| LB05 | monotone integral test | frequency sum <=2H/d |
| LB06 | original composite Weil, LB05 | Kloosterman nonzero sum |
| LB07 | Ramanujan divisor expansion | exact mean nonzero sum |
| LB08 | LB03–07 | uniform two-long smooth discrepancy |
| LB09 | local subset-count injection | tau^J<=d_(2^J) |
| LB10 | product count/harmonic sums | fixed divisor moment bounds |
| LB11 | LB01/02/08/10 | weighted smooth P3 |
| LB12 | V32 Brun coefficients, LB02 | exact S_U,S_G mean |
| LB13 | nonnegative product telescoping | B bound |
| LB14 | positive functionals, LB13 | complex discrepancy replacement |
| LB15 | fixed d pairs, LB11/12/14 | two-long E4 |
| LB16 | one d, LB11/12 | one-long E5 |
| LB17 | strict support/length margins | every log saving |
| LB18 | explicit step/bump | interval approximation and norms |
| LB19 | LB12/17/18 | sharp individual interval payment |
| PB01 | V28 CRT on shifted interval | delta X/G+R^6 |
| PB02 | V28 small prime count, reciprocal mass | normalized product-wall O(delta) |
| PB03 | same finite sieve nu=1 | unsifted product-wall O(delta) |
| PB04 | fixed delta smooth cutoff, PB02/03 | positive source product-wall transfer |
| PB05 | square-divisor union, fixed rank | actual repeated prime payment |

All LB/PB derivations specified, conditional on named frozen inputs and actual geometry/cap/floor bindings. LB03/06 classical input exact source binding pending; no independent theorem assumed by new axiom. Full F043 still requires shared F041 and actual whole-box licences, low-rank BV, mixed moments for Fourier tail and beta truncation. Long branch derivations should be shared once, not duplicated in F086. F086-local design remains OPEN at actual family admission and real recursive count licences; numeric certificates unchanged, construction LOCKED. No new Lean, no compile receipts, no axiom/sorry/admit/native_decide/unsafe.
