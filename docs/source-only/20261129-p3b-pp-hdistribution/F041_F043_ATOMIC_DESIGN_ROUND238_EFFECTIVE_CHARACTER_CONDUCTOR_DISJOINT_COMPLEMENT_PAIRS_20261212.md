# R238 — effective-conductor multiplicative operator and disjoint rough complement pair reduction

Baseline 341002ddf80b78651c39bb4d671100a49949456b (R237), branch compared identical. DESIGN ONLY. Preserve frozen 1106, literal rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. Reuse R226 fixed divisor moments, R230 smooth completion, R231 bad original complement support, R232 direct rough switch, R233 physical Ramanujan envelope, R234 nonunit reduction, R235 additional support, R236 internal quotient, R237 actual joint operator and pair moment. No added external theorem/axiom, production Lean edit, compile, kernel replay, acceptance or occupied census.

## A01 Actual multiplicative conductor multiplier, not uniform c

Use exactly R237 A01 original completed squarefree c>=2, original a0,f,l,k,z0 units c, z0=s1*s2, k=h1*s1-h2*s2 nonzero, actual original f and nonzero centered l, bounded original h,s weights, actual smooth w_c(l), original tuple-only selection gcd(abs(k),z0)<=G. Retain original c masks, weights and actual independent alpha_c,beta_c arrays. R237 proves sum_(u unit c) S(u,1;c) chi(u)=tau_c(chi)^2. If chi modulo squarefree c has primitive conductor m|c, its local factors are nonprincipal exactly at primes p|m and principal at p|c/m. With CRT additive unit scaling, a local nonprincipal Gauss sum has squared magnitude p by the elementary finite orthogonality proof in R237; principal local sum is -1 and squared magnitude 1. Thus EXACTLY |tau_c(chi)|^2=m, even at m=1, not merely <=c. No new external spectral estimate.

Let alpha_(c,m),beta_(c,m) be the actual alpha,beta weights grouped by their units modulo m, with all original c-unit restrictions retained. For chi induced from primitive chi_m, their character transforms are the same as the full arrays at chi. The operator contribution at this exact conductor is a sum with normalization 1/phi(c), multiplier tau_c(chi)^2, and transforms of alpha_(c,m),beta_(c,m) at chi_m (inversions/conjugations depend on Fourier convention and do not affect the norm). By Cauchy over actual primitive characters followed by positive enlargement to all chars modulo m and finite Parseval,
 |K_(c,m)| <= [m*phi(m)/phi(c)] ||alpha_(c,m)||_2 ||beta_(c,m)||_2
 <= x^eps (m^2/c) ||alpha_(c,m)||_2 ||beta_(c,m)||_2.
The last uses the original polynomial-scale elementary divisor/totient bound; constants uniform on nonempty dyadic blocks. This is an exact internal character decomposition of the original squarefree double-unit Kloosterman operator, not a new outer tuple subset. The original principal m=1 is paid by R237; no duplicate credit.

## A02 Product and rational energies at actual effective modulus

At fixed original c and actual m|c, group original (f,l) by f*l mod m, still retaining f,l unit c and smooth weight w_c(l). On original nonzero dyadic l~L, every nonzero signed integer product has at most x^eps multiplicity by fixed divisor bound, each residue modulo m contains O(1+FL/m) integer products in the actual product range, and total tuples O(FL). The R230 smooth upper weight is (D/c)(1+DL/c)^(-A), A fixed >=2. Thus squared norm of the actual shell <=x^eps (D/c)^2 (1+DL/c)^(-2A) F L (1+FL/m). Sum dyadic shells by triangle in l2, using bounded T(1+T)^(-2A), T^2(1+T)^(-2A) for T=DL/c. Obtain
 ||beta_(c,m)||_2^2 <= x^eps (F D/c+F^2/m).
The actual weights may vary with c; no joint distribution premise.

For alpha, upper bound ||alpha_(c,m)||_2^2 by a positive count A_m of original h,s tuple pairs (same original tuple-only gcd<=G selection) with z0,z0' units modulo m, k,k' nonzero, and
 k*z0' - k'*z0 =0 mod m.
Drop only c-dependent unit masks in this positive count. Actual a0 unit c ensures cancellation modulo m; if a0 not unit m the original carrier is empty. A_m independent of c. Put T0=H^2 S^2. As in R237 A03, nonzero integer differences are fixed polynomial-size, hence each pair contributes to at most x^eps m (meaning at most x^eps choices of divisor m, not x^eps multiplied by the value m). For zero difference, actual rational fibre multiplicity <=x^eps G(1+HG/S) by the true nonzero numerator, denominator scaling and linear h-solution spacing. For m~M there are O(M) possible moduli. Therefore
 sum_(m~M) A_m <= x^eps [T0^2+M T0 G(1+HG/S)].
Can restrict to squarefree m or any subset; no count at zero via divisors, no signed equidistribution claim.

## A03 Original effective-conductor block return

For m~M<=O(C) and c~C actual squarefree multiples of m, sum A01 over c,m. At fixed m there are O(C/m) c choices, with no extra floor on nonempty blocks. Use beta bound uniformly at c~C, original bounded c weight, and A_m independent of c in the positive count:
 sum_(c,m) |K_(c,m)| <= x^eps M sqrt(F D/C+F^2/M) sum_(m~M) sqrt(A_m).
Cauchy in m and A02 yield
 |W4_(conductor m~M,G)| <= x^eps M^(3/2) sqrt(F D/C+F^2/M) sqrt(H^4 S^4+M H^2 S^2 G(1+HG/S)).
The bound is on the exact selected internal character sector of the original completed double-unit squarefree kernel. No multiplication with previous independent signed interval savings. At M~C this recovers R237 A04. For M<=C the ratio of this positive envelope to the R237 full-scale envelope is <= M/C, since the first norm-factor ratio is <=sqrt(C/M), and the rational energy factor is nondecreasing in M. Constants for actual dyadic boundaries absorbed. Sum all M<=M0<=C at log-subpower loss, since each term of the squared envelope is monotone in M. In particular for G=1, D~Bstar=UR,C~Cstar=URS,F<=O(D), R237's nominal ratio is improved by M0/C:
 |W4_(m<=M0,G=1)|/Wstar <= x^eps (M0/C) [H^2 sqrt(F/D)+(H/S) sqrt(F C/D)],
 Wstar=Bstar*Cstar*S^2.
A sufficient strict gate is that displayed scale expression without x^eps <= x^(-4sigma). Use the unsimplified exact block inequality when not at max scales. This is a nonprincipal imprimitive conductor dispatch; principal m=1 already paid. Do not claim the sufficient gate holds on every occupied block or that all proper conductors satisfy it. Remaining m~C, including genuinely primitive chi, retains the nonzero rational-difference energy T0^2. Centered cancellation is not proved here. No actual same-family ClassicalInputs construction.

## B01 Refine R237 fourth-moment proof to a positive tuple envelope

Use literal R232-R237 direct one-free occupied owner, original normalized ordered complement tuples n~X<=O(sqrt N), n squarefree, rough and unit N after R231 charged original complement deletion, actual q~Q target-unit, sqrt N<=O(Q)<=O(N^.6), |rho|<=1, actual signed nonzero t with |t|<=K~N/Q and w=N+tq positive <=C0*N. Original moving interval, t unit n, r|n,r>1, and original H_q(t)=B_z(w) retained. R234 and R235 support reductions already charged on original scalar carrier; in particular w rough and unit N, optionally squarefree. Keep any exact selected residual r or tuple subset and all actual weights. Let F_n(q,t) be the original grouped signed contribution at n and F(q,t)=sum_n F_n. Define U_n(q,t) as sum of absolute magnitudes of actual individual tuple,r terms at this n, including original masks. Then |F_n|<=U_n, and U=sum_n U_n. All bounds below are on absolute individual term pair sums, not just the absolute value of a grouped signed array.

By R233 B01 the same positive physical envelope for U is U(q,t)<=L(w):=C log^C1(2N) tau(w)^C2 on actual w!=N. Put L=0 outside positive physical support or t=0. At fixed w there are at most tau(abs(w-N)) actual q,t, since q positive divisor of nonzero w-N. Thus for any fixed j=2,4 (also larger fixed integers if needed), sum_(q,t)L(w)^j<=C N log^C3 N by elementary fixed divisor moments and Cauchy. In particular sum_(q,t,t') L(w)L(w')<=C K sum_(q,t)L(w)^2<=C KN log^C4 N; and sum_(q,t,t')L(w)^2 L(w')^2<=C K N log^C5 N. This extends R237 B02 pair cardinality argument to arbitrary selected individual tuple-pair terms, since U_n are positive and all their products bounded by U(q,t)U(q,t')<=L(w)L(w'). Hence previously paid close/diagonal/shared physical prime pair sectors remain paid even after any further individual n,n' term-pair selection. No need to subtract a grouped signed bound and then assume it bounds selected subterms.

## B02 Local rough shared complement prime envelope with the centered term retained

For fixed p>z (prime), set U_p(q,t)=sum_(n:p|n) U_n(q,t) on the actual selected carrier. Since n squarefree, write n=p*m, p unit m. Any r|n either divides m or is p*r' with r'|m. On the retained q-unit-n carrier, exact kernel is C_r=c_r(w)-1/phi(r), and even without q-unit condition its centered term has norm <=1. By CRT, for p|r, |c_r(w)|=|c_p(w)||c_r'(w)| with |c_p(w)|<=1+p*1_(p|w); for p not dividing r use r'=r. Both cases give
 sum_(selected r|n,r>1)|C_r(t,q)| <= C (1+p*1_(p|w)) sum_(r'|m)(|c_r'(w)|+1).
This bound includes centered mean terms; no claim p|w if p|n. At most two r choices per r'. The factor 1/n=1/(p*m), and M(pm)<=C log^k N tau(m)^s since p prime and original fixed tuple profile. The same R233 B01 harmonic divisor moment proof on m~X/p now gives
 U_p(q,t) <= (1/p+1_(p|w)) L_1(w),
 L_1(w)=C log^C6(2N) tau(w)^C7.
Constants may be enlarged relative to L, uniform p even for X/p bounded (nonempty support). This is a true absolute individual term envelope on any selected r or tuple subset, with original H_q(t) bounded by 1 only in the positive estimate. L_1 has the same fixed moment bounds as L by B01.

## B03 Pay every shared complement prime in the actual coprime physical pair carrier

Retain distinct t,t' and gcd(w,w')=1 after R237 shared physical prime sector payment. Select individual pair terms with gcd(n,n')>1. Every common prime p>z by original roughness of n,n'. Enlarge only positive pair bounds by summing over such primes:
 sum_(n,n':gcd(n,n')>1) U_n(q,t) U_n'(q,t') <= sum_(p>z) U_p(q,t) U_p(q,t').
Use B02. On gcd(w,w')=1, product of indicators 1_(p|w)1_(p|w')=0. Thus RHS <= L_1(w)L_1(w') [
 sum_(p>z)1/p^2 + sum_(p>z,p|w)1/p + sum_(p>z,p|w')1/p ].
The first <=C/z by summing all integers; each of the last two <=C log(2N)/(z log z) by #primes>z dividing a positive integer <=C0 N. Therefore pointwise upper bound <=C z^-1 log(2N) L_1(w)L_1(w'). Sum actual q,t,t' using B01 moment and multiply by outer Q from Cauchy:
 Q sum_(actual pair terms,gcd(n,n')>1,gcd(w,w')=1) |individual products|
 <= C N^2 log^C8(2N)/z.
Since z exceeds every fixed log power, this is arbitrary fixed SQUARED log accuracy. Together with R237's shared physical pair sector (on the positive individual envelope B01), the entire shared n,n' sector is paid. This is stronger than merely observing that n|w,n'|w' imply gcd(n,n')=1 on the uncentered double congruence: it controls all centered terms and any selected r,r' sectors as well. No Brun expansion and no pointwise N^eps on the critical log accuracy. It does not imply the two disjoint complement coefficients are independent.

## B04 Pay cross overlaps of complement and opposite harmonic (optional stronger actual pair reduction)

Consider exact individual term pair selection p|n and p|t', with p>z, t' nonzero, and w'=N+t'q. Then p<=K and p does not divide N because n unit N. B02 gives positive factor (1/p+1_(p|w))*L_1(w) for first term sum, and second term U(q,t')<=L_1(w') after enlarging C. For the 1/p part, actual pair count with p|t' is O(Q K^2/p), since nonzero signed t' multiples count O(K/p). By Cauchy over these actual triples and B01 fourth-moment product bound, sum L_1(w)L_1(w') <= C NK log^C N /sqrt(p). Multiply by 1/p and outer Q gives C N^2 log^C N/p^(3/2).

For the indicator p|w part, p|N+tq and p does not divide N imply p unit t and q; at fixed t the actual q is in one class modulo p, with O(1+Q/p)=O(Q/p) choices since p<=K<=O(Q) on the stated high physical shells. Combine with O(K/p) actual t' multiples and O(K) t choices: triple count <=C Q K^2/p^2. Again Cauchy and B01 yields outer-weighted bound C N^2 log^C N/p. Summing this last bound over all primes p>z would NOT give a useful log saving; avoid that invalid triangle. Instead sum pair indicators over all p first, weighted by actual L_1(w)L_1(w'). At fixed triple, p must divide w and t', so at most O(log N/log z) such primes. The union of their triple sets has cardinal <=sum_(p>z) C Q K^2/p^2 <=C Q K^2/z. Apply Cauchy once on that union, and multiply by maximal count O(log N/log z). Outer-weighted bound <=C N^2 log^C N/sqrt(z). The 1/p part can be summed absolutely by convergent sum p^-3/2<=C/sqrt(z). Thus total cross-overlap sector p|n,t' for some p>z is paid at arbitrary squared fixed log precision, and the symmetric n',t sector likewise. The original t unit n and t' unit n' already impose same-side unit conditions. Since n,n' rough, after this payment one can also require gcd(n,t')=gcd(n',t)=1. No claim all primes of t,t' rough, or full gcd(t,t')=1. This is an actual pair-moment reduction only, not a scalar original signed subcarrier.

## B05 Remaining exact second-moment target and limitation

On the R237 outer Cauchy, after charged pair sectors and B03-B04, remaining distinct far pair terms have gcd(w,w')=1, gcd(n,n')=1, gcd(n,t')=gcd(n',t)=1, original t unit n,t' unit n', and no shared t,t' prime>z. Original n,n' unit N, q unit n,n' on chosen scalar reduction. All masks retain true tuple-dependent owner and rough physical support. Required remaining signed pair upper bound is O_A(N^2/(Q log^(2A) N)). It is not enough to use CRT to compute complete q means: on fixed coprime n,n',t,t' the centered factors can have zero complete-period mean, but their period may be as large as nn'~N while actual q interval is <=N^.6, and H_q(t)H_q(t') adds coupled small-prime residue conditions. No incomplete-interval cancellation theorem established here. Do not claim independent rough densities or cancel across unequal original owner/row carriers. The proof is confined to original one-free local route at stated physical scales; no-free/multi-short actual consumers and all outer aggregation still need valid estimates.

## Terminal

A01-A03 give true effective-conductor joint multiplicative operator dispatch with improved M-dependent product/rational energies. B01-B04 rigorously pay common n,n' and cross complement/opposite harmonic pair sectors even for centered terms, using actual positive individual tuple envelope and rough prime support; B05 records exact remaining disjoint correlation. Generic F041 primitive high conductor rational difference cancellation and same-family eight-field construction, F043 coprime far pair and complete consumer return/raw hTail remain OPEN. Full87 prior record 27408/32768 not re-censused; construction_ready=false. No added external theorem/axiom, production Lean edit, compile, kernel replay or acceptance. A/C/G19 untouched.
