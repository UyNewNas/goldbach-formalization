# R246 — presieve-preserving product character sieve and fixed-numerator rational collision energy

Baseline b44e92f5e5cfb9b7c93281513d47f829d03b5273 (R245), branch compared identical. DESIGN ONLY. Preserve frozen 1106, literal rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. Reuse R223 elementary exact character expansion, R224 primitive Gauss orthogonality, R228 log-free spacing and totient bounds, R229 actual rough occurrence profile, R232 direct switch, R234 nonunit payment, R237/R245 joint operator. No new external theorem or axiom, production Lean edit, compilation, kernel replay, acceptance or occupied census.

## B01 Exact physical product sequence, no Brun expansion in the critical direct carrier

Use precisely R232-R234 original one-free occupied owner/free prefix, literal normalized ordered complement tuple g with n=prod factors~X<=O(sqrt N), positive original free prefix/owner interval [L_g,U_g], n*v<=C0 N, actual q~Q<=O(N^.6), target-unit, original arbitrary physical subset and |rho(q)|<=1. Retain actual tuple coefficient b_g (norm<=1 after original scalar extraction), original rough mask B_z(w). R231 original rough complement bad-support payment permits n squarefree and unit N; n=1 and original primitive mean comparison handled separately by R232. The proof here estimates the actual switched reduced-conductor carrier, not the original mean comparison, which may use its previously charged Brun estimates. Actual signed t=(n*v-N)/q on hit, t!=0 when n>1 in the switched centered kernel, original t unit n, positive w=N+tq<=C0 N, exact moving interval nL_g-N<=tq<=nU_g-N. R232 switch and R234 allow restricting q unit n after arbitrary fixed log accuracy error, on any n,r-only selected actual reduced r|n,r>1 carrier. No new arbitrary q,t-dependent deletion. Work on full such selected carrier, with original q-only support/rho retained EXACTLY. No positive q completion or changed coefficient.

Set signed integer j=t*q, j!=0, 0<N+j<=C0 N. Then t unit n and q unit n jointly are equivalent to gcd(j,n)=1. At fixed j, each original positive q dividing j determines unique signed t=j/q; the original t interval is EXACTLY j in [nL_g-N,nU_g-N]. Any common containing |t| bound is automatic from physical w support and q~Q; do not introduce an additional incompatible t filter. Define
 Z(j)=1_(j!=0,0<N+j<=C0 N) B_z(N+j) sum_(q actual,q|j) rho(q)
 on a containing integer interval of length O(N), zero elsewhere.
Here q actual includes original target-unit mask and original rho support; no invented arbitrary weights, no removal of original signed q. All original coarse roughness in w remains as B_z(N+j) exactly. The moving owner is now an exact integer j interval I_g independent of q. No Brun projector or term count in this critical product route. Original fixed chart/profile/Abel prefix hypotheses must hold: the original free one/log profile is already reduced to unweighted prefix as in R61/R232; extra t-dependent weights not of this form require their own valid reduction.

Let Z2=sum_j |Z(j)|^2. Using B_z<=1 only for the positive norm, |rho|<=1, and j nonzero |j|<=C'N, expand divisor count square. Number of signed nonzero multiples of lcm(q,q') in support <=C N/lcm(q,q') (no extra floor, vanishes when modulus exceeds support). Thus
 Z2<=C N sum_(q,q'~Q) gcd(q,q')/(q q') <= C N log(2Q).
For last inequality use gcd(q,q')<=sum_(d|q,d|q')d, q positive dyadic, d<=C Q, sum_(q~Q,d|q)1/q<=C/d, uniformly even at d~Q since count O(Q/d) on nonempty support. Summation sum_d 1/d<=C log(2Q). This is sharper than using tau(j)^2 with all divisors (N log^3 N). No prime distribution or rough independence assumed. Z2 is an actual norm and may be substantially smaller; keep it in final gate.

## B02 Exact multiplicative expansion on the original squarefree unit carrier

For each original r|n,r>1, on q,t unit n the original centered reduced kernel from R232/R234 is C_r(t,q)=c_r(N+j)-1/phi(r). R223 proves exact finite character identity on units j mod r:
 C_r(t,q)=sum_(chi mod r,chi!=1) |tau_r(chi)|^2/phi(r) * conjugate(chi(-N)) * chi(j).
The phase convention follows by writing u=-j/N unit r and c_r(N(1-u))=c_r(1-u), then computing its multiplicative Fourier coefficient by finite Gauss orthogonality. Principal multiplier exactly 1/phi(r) for squarefree r. For actual nonprincipal chi induced from primitive chi0 modulo ell|r, write a=r/ell, e=n/r. Since n squarefree, e,a,ell pairwise coprime and rough; ell>1. Actual Gauss squared magnitude exactly ell by local prime Gauss identity as R238. On the original unit-j-n carrier the induced character equals chi0(j) times 1_((j,ea)=1), with chi0 extended by zero at nonunits ell. This replaces both original q,t unit masks exactly; no extra mask needed. At fixed e,a, n=ea*ell is unique at ell, original r=a*ell, and actual conductor carrier is a subset of primitive chars ell~L=X/(ea), with ell<=O(sqrt N). Original phase conjugate(chi0(-N)) and coefficient ell/[n phi(a ell)] independent of j, q. Elementary R228 totient bound gives
 ell/[n phi(a ell)] <= C loglog(3N)/(a X)
 since n~X. Keep original tuple weights, r selection, exact I_g and unit mask (j,ea)=1. Thus for fixed e,a the exact signed sum is over actual ell,primitive chi0,tuple g at n=ea ell:
 b_g * [ell/(n phi(a ell))] * conjugate(chi0(-N)) * sum_(j in I_g) Z(j)1_((j,ea)=1) chi0(j).
No Brun count, no t/q independent density, no approximation of moving endpoints. This handles actual selected r (including all high r=n) without introducing new characters outside exact original subset, except in positive bounds below.

## B03 Elementary log-free primitive sieve and exact interval allocation

R228 B01 gives elementary log-free additive large sieve for reduced fractions b/ell, ell~L, using nonnegative triangular interval majorant and spacing c/L^2. By finite matrix duality its dual form on a consecutive integer interval of length Y is
 sum_(ell~L,b unit ell)|sum_j z_j e_ell(bj)|^2 <= C (Y+L^2) sum_j |z_j|^2.
Use R224 finite primitive Gauss identity at modulus ell and full character orthogonality: for primitive chi, sum_j z_j chi(j)=1/tau(conjugate chi) sum_(b unit ell) conjugate(chi(b)) sum_j z_j e_ell(bj); |tau|^2=ell. Summing only primitive then enlarging positive character square to all chars gives at most phi(ell)/ell times the additive numerator energy, <= that energy. Thus
 sum_(ell~L,chi primitive)|sum_j z_j chi(j)|^2 <= C (Y+L^2) sum_j |z_j|^2.
No added classical large-sieve theorem or selectable N^eps loss in this estimate. Works for signed integer j by translation of additive exponent or direct finite identity. Actual subset ell,chi can be retained in the positive sum.

Embed the signed physical j interval of length O(N) in one fixed binary interval tree of depth O(log(2N)); each exact integer owner interval I_g is a disjoint union of maximal binary blocks, at most two blocks per level. This elementary fact follows by taking maximal contained blocks; three same-size consecutive blocks would contain a parent, contradicting maximality, and blocks occur only at the two interval boundaries at a given level. For each fixed level and block I, collect all actual original tuples g at n=ea ell whose own I_g decomposition includes I, with signed coefficient B_(n,I)=sum b_g (restricted to the selected original r carrier). If M(n) counts actual normalized complement tuples, then sum_I |B_(n,I)|^2<=2 M(n)^2 at this level: sum_I absolute counts <=2 M(n), each count <=M(n). No assertion of equality between grouped coefficient and positive count.

At fixed e,a and level apply Cauchy over I,ell,primitive chi0 on original signed expansion. First factor squared is bounded by
 C (loglog(3N))^2/(a^2 X^2) * L * A_(ea)
 <= C (loglog(3N))^2 A_(ea)/(e a^3 X),
 A_d=sum_(n~X,d|n) M(n)^2.
This uses #primitive chars ell<=ell and at most 2 block allocations per original tuple per level. Second factor squared, by the above log-free primitive sieve on each I with z_j=Z(j)1_((j,ea)=1)1_(j in I), <=C (N+L^2) Z2<=C N Z2 since L<=O(sqrt N), and the blocks at each level are disjoint. Do not sum all levels in this second factor and then forget their multiplicity. Triangle over O(log N) levels yields the exact fixed e,a bound
 |E_(e,a)| <= C log(2N) loglog(3N) sqrt(N Z2 A_(ea)/(e a^3 X)).
All original intervals and signed tuple weights retained. For a selection depending only on n,r or on exact conductor ell, the same bound is valid (subset in first positive factor); an arbitrary selection coupling j with tuple beyond its interval and unit condition is not justified. This is a direct physical product route, not R235 quotient bound with an uncharged Brun expansion.

## B04 Sum all actual quotients without a power loss and obtain fixed log precision

All e,a divide original rough n. For each e,a, A_(ea)<=A_e. Sum a^{-3/2} over all positive integers at a fixed constant cost (positive enlargement only). Cauchy in actual rough e gives
 sum_(e rough<=C X) sqrt(A_e/e)
 <= [sum_(e rough<=C X)1/e]^(1/2) [sum_e A_e]^(1/2).
Here e=1 included. By original R229 chart bounds log z comparable log N/(loglog N)^3 and elementary Chebyshev reciprocal-prime estimate, the harmonic sum <=prod_(z<p<=C X)(1-1/p)^(-1)<=(loglog(3N))^C with fixed C. This is the same elementary Euler product argument as R229 B02. Also sum_e A_e<=sum_n M(n)^2 tau(n)=A_tau, no pointwise divisor-subpower loss. Consequently for the entire actual selected original reduced-character carrier,
 |E_direct| <= C log(2N) (loglog(3N))^C sqrt(N Z2 A_tau/X)
 + O_A(N/log^A N)
 where the last term represents previously charged R231/R234 deletions and (when returning to original full one-free discrepancy) R232 already established mean/special corrections at suitable precision on its actual permitted shells. Do not assert a new proof of those prerequisites at unverified Q scales; the product character estimate itself only needs the stated X<=O(sqrt N), original product cap and valid switch. In particular on the high physical shell of R232-R245 all cited prerequisites apply. Crucially no B_N factor and no N^eps in the main displayed bound. Constants fixed independent of N on actual fixed chart/profile.

If the actual original complement has k>=1 nonunit rough factors (k<=11), R229 B03 extends to A_tau: M(n)^2 tau(n)<=M(n) k^Omega(n) 2^Omega(n)=M(n)(2k)^Omega(n), since tau(n)<=2^Omega(n). Expand M(n) by actual ordered tuples; weight (2k)^Omega completely multiplicative. Apply R229 B02 to each of k actual nonunit factors (unit slots no false saving), with fixed weight parameter 2k; hence A_tau<=C X log^(-k)(2N)(loglog(3N))^Ck. Combined with Z2<=C N log(2N), obtain
 |E_direct| <= C N (log N)^((3-k)/2)(loglog N)^Ck + O_A(N/log^A N).
At exact dense X~sqrt N, for k>=4 this supplies a strict local logarithmic gain for every fixed B<(k-3)/2, without any expansion of the original rough mask in the critical term. For k=11, B<4. This is a genuine fixed-log bound at the formerly subpower-loss endpoint of R235, not arbitrary fixed log precision. It does not prove required log-17, especially after original scalar/owner/chart aggregation; k<=3 not guaranteed a strict log gain. No claim that all actual occupied high rows have k>=4. No assumption of uniform rho sparsity beyond actual |rho|<=1. The more informative actual sufficient gate is
 Z2*A_tau/X <= C N/[log^(2B+2)(2N)*(loglog(3N))^(2C)]
 (choose strict additional reserve for fixed unknown polylog factors).
This gate keeps both actual product coefficient energy and complement energy. Further progress must bound these actual energies more strongly or exploit signed product-character correlation, not simply add a Brun expansion to this new route. No-free/multi-short, all consumer coverage, original raw hTail and full F043 remain OPEN. No new occupied rank.

## A01 Stronger exact rational energy by fixed original numerators

Return to R245 original W4 nonzero rational k/z0=h1/s2-h2/s1, s_i~S positive, h_i signed nonzero |h_i|<=H, original bounded coefficients and unit masks. R245 A01 proves total exact rational collision energy <=x^eps H S^3 without artificial gcd truncation. Obtain complementary bound by fixing all four signed nonzero numerator variables h1,h2,h3,h4, and the first two denominators s1,s2. There are O(H^4 S^2) choices. For any resulting nonzero reduced rational u/b, b>0, the other pair must satisfy
 h3/s4-h4/s3=u/b.
Equivalently
 (u*s4-b*h3)(u*s3+b*h4)=-b^2*h3*h4.
The RHS is nonzero polynomial-sized in x because b>0 and h3,h4 nonzero. Each signed factorization determines at most one s4 and one s3 because u!=0. Divisor bound gives <=x^eps actual ordered positive denominator pairs in their original dyadic ranges. No divisor count at zero; k=0 is separate already paid original diagonal. Therefore the entire exact rational equality energy is bounded by
 x^eps min(H S^3,H^4 S^2).
This is a true unrestricted tuple equality count, not a restriction on gcd(k,z0). It improves R245 when H^3<S (up to fixed constants).

## A02 Return to full original joint f,l multiplicative operator

Use R245 A02 exact double-unit completed kernel on all original c (not just squarefree), original bounded weights and actual f,l unit masks, nonzero original rational k/z0. Actual alpha collision for nonzero rational difference still counted by divisibility of k*z0'-k'*z0 and at most x^eps c for each pair, hence <=x^eps H^4 S^4 across c. Exact rational equality pairs from A01 may contribute to O(C) actual c~C. R237/R245 original product energy remains ||beta_c||_2^2<=x^eps F(D+F)/c. Same operator norm <=c via finite Gauss decomposition. Cauchy over c gives
 |W4_(all c,double-unit)| <=x^eps C sqrt(F(D+F)) sqrt(H^4 S^4+C min(H S^3,H^4 S^2)).
This holds on the entire actual original double-unit carrier; arbitrary additional compatible tuple-only or independent f,l-only restrictions with original magnitude/support can only reduce positive energies. At maximal D~Bstar=UR,C~Cstar=URS,F<=O(D), normalize Wstar=Bstar*Cstar*S^2:
 ratio <=x^eps [H^2 sqrt(F/D)+min(sqrt(F H),H^2 sqrt(F/S))].
The literal sufficient strict gate is the bracket (or exact unsimplified envelope) <=x^(-4sigma), with actual fixed constants and selectable epsilon. In particular the second term can be strictly small when F H^4/S has a strict power margin, a sharper requirement than R245 where sqrt(F H)>=1 on nonempty blocks. But frozen FH/S small alone does not imply F H^4/S small; generic large H remains open. No claim new gate covers all actual blocks or new rank. Nonunit sectors and same-family eight-field spectral provider remain separate. No production formula acceptance.

## Terminal

B01–B04 establish exact product-variable preservation of actual presieve and moving owner, physical restricted-divisor coefficient energy, log-free primitive sieve with exact binary interval allocation, and all-quotient summation with rough harmonic/energy weights. This removes the Brun term-count loss in the critical direct carrier and yields genuine local fixed logarithmic gain at dense X~sqrt N when k>=4, at most B<4 from this bound for k<=11 before external aggregation. Does not prove raw hTail log-17. A01–A02 strengthen unrestricted exact rational collision energy via nonzero fixed-numerator factorization and return to general-modulus double-unit joint operator, with explicit conditional gate and no generic strict high-scale saving. F041 actual same-family eight-field construction, F043 remaining strict-log/complete consumer return/raw hTail remain OPEN. Full87 prior record 27408/32768 not re-censused; construction_ready=false. No new external theorem or axiom, production Lean edit, compilation, kernel replay or formula acceptance. A/C/G19 untouched.
