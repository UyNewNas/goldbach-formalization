# Round 95 — nonunit affine completion and payment of its missing zero q axis

Baseline 6512c1b3ed93f325137e73c3217eb67411efa943, R94 re-read blob 7078110eac171c42c2fb70f892e43ba6ceb67b5d. DESIGN ONLY. Frozen 1106, actual rho, S1/S2, hTail, F041 eight canonical fields and four NumericGates unchanged. New exact double completion for arbitrary affine step, including nonunit step; exact restricted Ramanujan expansion and zero-q-axis payment for all remaining sieve terms on R71. This closes R94's missing completion/zero-axis subbranch, not its nonzero signed kernel. No new external theorem or axiom, Lean edits/compile, accepted formula or actual row census.

## S01 exact inputs

R94 pinned above, R93 blob 21e7cda7e3a6daf7f93739d7349d94c2a128a1af and R92/R91 exact residual. Frozen analytic appendix 7cf3bbb16cd8924565eb439e474e0674f04631da, ana:W2-definition, ana:first-Cauchy, ana:W3-definition, ana:bare-Cauchy-factor. Work only with original sharp retained q positive majorant R75. Fixed d positive, f signed nonzero |f|~F, a=df, n1,n2~U, n2=n1-aq, r1,r2~R,s2~S,c=n1*r2*s2. Exact Iq independent of r1,s,h, dFQ<=C U. Original r1,n2 units mod c; original s,s'~S units mod Nc, one-bounded lambda'_s, fixed signed interval omega, nonzero |h|,|h'|<=H. H>=1 on nonempty support and H<=S eventually; all lengths polynomial in x. W*=U²R²S³; R73/R75 retained bound |Wbare|²<=x^eps U²/(d Q² R² S³) W3_q. Original outer cuts leave gcd(|a|,c)<x^(4sigma), G_N=gcd(|Nf|,c)<x^(4sigma), c not dividing Nf. m=c/G_N, A0=Nf/G_N unit modulo m. R93 effective modulus v=L/r_L divides m, t'=tr, t' v M=m r_M, M,r_M positive integers. v>UR*x^.001 in remaining region, so v>=2 for large x. Coefficient mu(e)mu(r)/phi(M). Retain all previous b-independent inner masks, including fixed far pairs, g4<x^4sigma, and actual integer k cutoff. k=hs'-h's!=0,t'|k. Do not restore exact E gcd mask inside one sieve term. Actual phase e(A0 inv(M) r_M (k/t') inv(r1 n2 ss')/v). All factors other than k/t' are units modulo v. No b-dependent masks or R76 smoothed extension. R94 already paid both axes for gcd(a,v)=1 and zero r1 for all a; this round extends to gcd(a,v)>1 without double-counting.

## A01–A04 exact completion with nonunit step

A01 R94 A01 outer unit-mask inclusion-exclusion does not require gcd(a,v)=1: for r1 expand primes of c outside v, r1=e1 u, e1 squarefree coprime v, u in exact divided integer interval Iu with gcd(u,v)=1. For n2, if some prime p|gcd(a,c) also divides n1 the sample is empty. Otherwise such primes never divide n2. Expand all remaining primes of c outside v not dividing a by inclusion-exclusion, giving q=q_e+e2 w, e2 squarefree coprime a v, w in exact interval Iw. Put n0=n1-a q_e, a'=a e2. Then n2=n0-a'w. Retain gcd(n2,v)=1. Signed coefficient mu(e1)mu(e2), number of terms <=tau(c)^2. Empty intervals contribute zero. |Iu|<=C R, |Iw|<=C Q for nonempty dyadic scales. All intervals independent of original inner h,s. Let g=gcd(|a'|,v)=gcd(|a|,v), v0=v/g. g<x^4sigma by original outer cut, and gcd(n0,g)=1 unless sample empty.

A02 Periodicity of n0-a'w modulo v as a function of w is exactly v0. Since gcd(a'/g,v0)=1, mapping w mod v0 to n mod v with n≡n0 mod g is bijective: n0-a'w generates the entire coset, and injectivity follows from v|a'(w-w') iff v0|w-w'. Write beta as any integer inverse of a'/g modulo v0; if v0=1 choose beta=0 and unique residue w=0. On that coset,
 w≡beta (n0-n)/g mod v0.
Thus for j mod v0, e(jw/v0)=e(j beta(n0-n)/v), exact because n0-n divisible by g. Integer choices of beta,j do not matter on coset. This is not an inverse of a' modulo v. Define normalized coefficients F_{Iu,v}(l)=v^-1 sum_{u in Iu} e(-lu/v), F_{Iw,v0}(j)=v0^-1 sum_{w in Iw}e(-jw/v0). Exact completion by finite orthogonality, including periodicized interval counts and v0=1. F(0)=interval cardinality/modulus; for nonzero centered index absolute <=1/(2|index|).

A03 For fixed inner tuple put z0=k/t', theta=A0 inv(M) r_M z0 inv(e1 ss') mod v. Then gcd(theta,v)=gcd(z0,v). The exact joint restricted kernel is
 T_{v,g}(theta;l,J;n0)=sum_{u,n mod v units, n≡n0 mod g} e((theta inv(un)+l u+J n)/v).
Actual completed sample equals
 sum_{l mod v,j mod v0} F_{Iu,v}(l) F_{Iw,v0}(j) e(j beta n0/v) T_{v,g}(theta;l,-j beta;n0).
No factor g from multiplicity of w since period v0 chosen exactly; using v instead would require a compensating factor. For g=1 this is R94 A02. For v0=1 all w are zero-frequency in this representation. This identity retains actual mu(e1)mu(e2) and outer coefficient.

A04 Finite additive orthogonality of congruence gives for every J
 T_{v,g}(theta;l,J;n0)=g^-1 sum_{z mod g} e(-z n0/g) T_v(theta;l,J+z v0),
where T_v is R94 ordinary two-unit kernel. This is exact; no enlargement of actual sample. CRT prime-power rules of R94 K02 apply to each summand (including any locally vanishing mode). If j!=0 mod v0, then J=-j beta is nonzero mod v0 and every J+z v0 is nonzero mod v (since beta unit mod v0). Thus new nonzero q axis connects solely to ordinary nonzero second Fourier modes. If j=0, lifts include zero and nonzero multiples of v0; cannot claim the entire axis is the ordinary j'=0 kernel. The remaining signed sum still requires genuine cancellation.

## Z01–Z04 exact restricted Ramanujan and zero q axis payment

Z01 Define for fixed n0 with gcd(n0,g)=1 and unit u
 C_{v,g}(theta inv(u);n0)=sum_{n mod v units, n≡n0 mod g} e(theta inv(un)/v).
By inversion of n, set x=inv(n) modulo v. Then x≡x0 mod g, where x0 is an inverse of n0 mod g (for g=1 congruence vacuous, choose 0). The unit mask at primes p|g is automatic. Expand remaining unit mask by inclusion-exclusion over squarefree d0|prod_{p|v,p not dividing g} p. For each d0, CRT gives unique x_d mod g d0 with x_d≡x0 mod g and x_d≡0 mod d0. Since g d0|v, complete geometric sum along x=x_d+g d0 z yields
 C_{v,g}(theta inv(u);n0)
 = sum_{d0} mu(d0) (v/(g d0)) 1_{v/(g d0)|theta} e(theta inv(u) x_d/v).
All divisibility exact since u unit. If divisor condition holds, choose x_d divisible d0, write x_d=d0 y_d. Let D0=v/(g d0). Then phase is e((theta/D0) y_d inv(u)/g). This remains true for g=1, in which case phase1. Therefore the function of u in C depends only on u mod g. Also |C|<=tau(v) gcd(theta,v) because each contributing D0 divides both theta,v. Includes theta=0; no bound requiring theta unit.

Z02 In j=0 axis, T_{v,g}(theta;l,0;n0) is sum over u units mod v of e(lu/v) times the function in Z01. That function depends on u mod g, but the unit mask modulo v may include primes outside g. To get correct frequency support, expand the u unit mask over squarefree d1|prod_{p|v,p not dividing g} p, retaining units modulo g. On each d1 term, fix residue u0 mod g unit and u≡0 mod d1; then u lies in one CRT class modulo g d1, with v/(g d1) lifts. The geometric sum in u forces v/(g d1)|l, otherwise zero. Consequently the absolute contribution of a fixed d0,d1 to the complete kernel, using only triangle over u0 mod g and |phase|=1, is <= D0 * v/d1 * 1_{D0|theta} 1_{v/(g d1)|l} (since phi(g) v/(g d1)<=v/d1). This is important: it would be WRONG to assert v/g divides l for the whole kernel without retaining unit-mask corrections. The d1 inclusion-exclusion costs only divisor subpower, and its exact factor 1/d1 cancels the potentially weaker frequency support.

Z03 For centered l!=0 mod v with v/(g d1)|l, harmonic geometric bound gives sum |F_{Iu,v}(l)| <= C (g d1/v) log(2v) (if no nonzero multiples the sum zero). Multiply Z02 kernel factor v/d1 and sum d0,d1: <=x^eps g gcd(theta,v). Thus the entire nonzero-r1-frequency part of the zero-q axis after multiplying F_{Iw,v0}(0)=|Iw|/v0<=C Q g/v is
 <= x^eps Q g²/v gcd(z0,v)
per original inner tuple. This is exact support-based payment, not assuming gcd(theta,v)=1 or dropping unit masks. The l=0 part was already paid universally by R94 Z03; it agrees with l=0 in double completion after summing j because both are exact completion of the same q sample. Exclude l=0 from this new estimate so no overlap. In g=1 case the bound is also valid and at least as useful as R94 zero-q axis; use existing R94 result there rather than count twice. If v0=1 all j=0, this estimate plus l=0 covers all modes on that subdomain.

Z04 Include 1/phi(M)<=x^eps/M and original fixed masks. For fixed nonzero k, number of original h,h',s,s' tuples <=x^eps HS (fix h,s', factor nonzero h's=hs'-k). Then for 0<|k|<=K,t'|k,
 sum gcd(k/t',v) <=x^eps HS (K/t') tau(v)
by divisor sums over nonzero signed multiples. Hence normalized by RQ S² the added zero-q l!=0 contribution is
 <=x^eps (g²/R) H K/(S M t' v)
 =x^eps (g²/R) H K/(S m r_M).
For K=4HS, <=x^eps (g²/R) H²/m. On R71, H²/m<=x^(-.20134125) (R90), g<x^4sigma, R>=1/2 on nonempty dyadic block, sigma<=5e-7. Thus <=x^(-.20133725+eps). Divisor index summations cost selectable subpowers, actual outer tuples O(F U R S) with dFQ<=C U return <=x^(-.20133725+eps) W*/d. Strictly exceeds required 2sigma. This is a genuine new payment of previously missing nonunit-step zero q axis. Together with R94 universal r1 zero and unit-step axes, both zero axes now paid for every affine step on stated R71 domain. Does not claim payment of nonzero j,l for g>1.

## R01–R02 remaining core and original return

R01 Exact disjoint order: retain R93 previous payments and b-independent residual; perform A01–A04 on remaining original terms; remove l=0 for all j by R94 Z03; remove j=0,l!=0 by R94 Z02 in g=1 or Z04 in g>1. On remaining l!=0 mod v, j!=0 mod v0, ordinary kernel representation A04 contains only nonzero second modes (though local coefficients may be nonunits). Need signed bound for full aggregate over original coefficients, actual outer tuples and completion weights, <=C(W*/d)x^-2sigma with strict selectable reserve. UNPROVED. Prime-power vanishing from R94 does not settle squarefree moduli and unit phases; no new external estimate assumed. Do not claim that finite average A04 pays all nonzero q modes or allows replacement of interval weights by arbitrary independent weights. R88 independent norm limitation remains.

R02 Original F041 eight actual classical source-to-Lean bindings/P43 source and receipt, general F043 discrete word geometry beyond R71 and P57/P01/P62 full consumer return remain open. No original gate change and no inhabitant of original LegalPartition G3 from this derived route. No actual row census, no Lean edits/compile or formula acceptance. 11 nodes S01,A01–04,Z01–04,R01–02. construction_ready=false.
