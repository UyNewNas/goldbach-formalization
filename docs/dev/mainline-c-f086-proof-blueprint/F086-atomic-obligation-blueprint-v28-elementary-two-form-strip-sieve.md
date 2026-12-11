# F086 V28 — elementary two-form upper sieve for boundary payments, independent of enhanced PP

Baseline V27 3b30ed65e5fe732be26061ca7991072ff2e74a70. DESIGN ONLY, no Lean source/build, no numeric replay. Original S1 E=false, H248, n48, K0, B48 and all 16 policies unchanged. The frozen paper b09e5791235ea2249ebc100db9d728251b276efa, proof-library/source/prefix-sieve-interface.tex, Order of limits and use in the integrals, explicitly says discarded boundary strips can be bounded with a classical sieve. This note derives that elementary coarse sieve, not a new external theorem. It removes the enhanced signed PP dependency for VP14 and VP20 where the positive residual and cutoff floors hold. It does not replace sharp switched costs or ordinary signed lower/upper estimates.

## 1. Exact carrier and two-form local residue counts
Fix a finite original occurrence with k old ordered prime slots (include the extra least prime q in the band carrier PS01 when present). Write B for their product, X=N/B. V27 PS05 gives X>=N^ell, ell>0, for band and omitted chart with actual alpha>=2 and L>=ell. Assume all marked primes and actual residual rough cutoff >=N^eta for some fixed eta>0; finite-depth graph fixes eta before N. Take c=min(ell/16,eta/2)>0, R=N^c, y=R^(1/8). For large even N, 2<=y<N^eta, so p<=y prime never divides B. For every r counted with r>=1, Br<N, residual roughness implies r has no prime factor <=y. If additive prime P=N-Br>y, also P has no such prime factor. Consequently r avoids the roots of r(N-Br)=0 mod p. For p<=y, B invertible mod p: roots 0 and N/B, distinct iff p∤N, so nu(p)=1 if p|N and 2 otherwise. At p=2, N even gives nu=1. Thus 0<g(p)=nu(p)/p<1. This holds even if B shares a large prime with N; do not need gcd(B,N)=1 for this upper bound. By CRT for squarefree d composed of primes<=y, nu(d)=prod nu(p), g(d)=nu(d)/d and number of r in positive integers r<X with d|r(N-Br) differs from X*g(d) by at most nu(d) (endpoints: each residue count differs from real interval length/d by <=1). No assumption that r squarefree.

Small prime P<=y: globally per occurrence, for each P prime with P<N, B divides N-P. The number of distinct prime divisors of N-P >=N^eta is <=1/eta (product<=N). Even with repeats, number of ordered k-slot words <=max(1,ceil(1/eta))^k. Once B known r determined. Thus total omitted prime outputs <= const*y, including r=1 if applicable. Bounded nonnegative weights multiply the constant; no multiplicity lost. This is o(H_N) since c/8<1 and original singularSeries has fixed positive lower bound. For general fixed chart weights bounded by C, same upper after multiplying C. Keep occurrences separately.

## 2. Explicit finite Selberg weight algebra (no fundamental lemma)
Let D consist of squarefree d<=R with all prime factors<=y, including 1; divisor-closed. Let h(d)=prod_(p|d)(1/g(p)-1)>0, h(1)=1; G=sum_(d in D)1/h(d)>0. Define z_l=mu(l)/(h(l)*G) for l in D, and
  lambda_d*g(d)=sum_(l in D,d|l) mu(l/d)*z_l.
This is finite Mobius inversion: sum_(d in D,l|d)lambda_d*g(d)=z_l, by exchanging sums and using sum_(l|d|m) mu(m/d)=1_(m=l). lambda_1=sum_l mu(l)z_l=1 since mu(l)^2=1 on D. For a survivor r, only d=1 divides r(N-Br) among D, hence indicator<= (sum_(d in D,d|r(N-Br))lambda_d)^2 for ALL r, including nonsurvivors (square nonnegative). Finite square expansion and CRT give upper count <=X*J+error, where
  J=sum_(d,e in D)lambda_d lambda_e g(lcm(d,e)).
Multiplicativity gives g(lcm)=g(d)g(e)/g(gcd), and 1/g(gcd)=sum_(l|gcd)h(l) by expanding product (1+h(p)). Reorder finite sums:
  J=sum_(l in D)h(l)*(sum_(d in D,l|d)lambda_d*g(d))^2
   =sum_l h(l) z_l^2=1/G.
Absolute lambda_d <= [sum_(l in D,d|l)1/h(l)]/[g(d)*G] <=1/g(d)<=d since nu(d)>=1. Remainder <=sum_(d,e in D)|lambda_d lambda_e|nu(lcm(d,e)) <=R^6: <=R^2 pairs, each <=R^2*R^2 since nu(m)<=m<=R^2. Hence survivor count <=X/G+R^6. All weights fixed from N and local residue counts; no use of a signed PP assertion.

## 3. Explicit G lower via finite Euler product and Markov, no asymptotic sieve needed
Let P_y be the finite prime set <=y and Z=prod_(p in P_y)(1+1/h(p))=prod(1-g(p))^-1. On all squarefree divisors d of prod P_y (not just d<=R), put probability mass (1/h(d))/Z. Finite product expansion verifies normalization and P(p|d)=g(p). Thus expectation log d=sum_(p<=y)g(p)log p <=2 sum_(p<=y)log p/p <=4 log y. Last bound elementary: for Y=floor(y)>=2, floor(Y/p)>=Y/(2p) for p<=Y, and sum_(p<=Y)floor(Y/p)log p<=log(Y!)<=Y log Y (factorial prime multiplicity); divide by Y/2. Hence by Markov P(d>R)<=4 log y/log R=1/2. Since primes<=y, retained d<=R exactly D; G>=Z/2.
For p∤N, p>=3, (1-2/p)^-1 >=(1-1/p)^-2, from (1-1/p)^2>=1-2/p. For p|N the factor is (1-1/p)^-2*(1-1/p). Therefore
  Z >= [prod_(p<=y)(1-1/p)^-1]^2 * prod_(p<=y,p|N)(1-1/p).
Finite Euler product dominates harmonic sum over n<=floor y: all prime factors of such n <=y. This yields >=log(floor y+1)>=log y via integral comparison. For original even-N singular series C_N=C_* prod_(p|N,p>2)(p-1)/(p-2) with fixed C_*>0 (bind exact source normalization; if source factors differ by fixed positive normalization adjust C_*), for every odd p, (1-1/p)^-1=p/(p-1)<=(p-1)/(p-2). Therefore prod_(p<=y,p|N)(1-1/p) >= C_*/(2 C_N). Consequently
  G >= (C_*/4) * log^2 y / C_N.
This proof only needs fixed positivity and Euler factor identity of original singular series, not an upper bound uniform in N for C_N. Source binding of exact C_* and harmonic product still required; do not replace C_N by a constant upper bound.

## 4. Uniform count bound and band payment
Since log y=(c/8)log N, X/G <= [256/(C_* c^2)] C_N X/log^2 N. Also R^6=N^(6c)<=N^(3ell/8), while X>=N^ell and C_N>=C_*>0, so eventually R^6<=C_N X/log^2 N uniformly for every B in this fixed chart. Thus for P>y
  #r <= D0 * C_N N/(B log^2 N)
where D0=1+256/(C_* c^2) fixed independent of strip width in common compact chart. Sum over exact labelled prefixes, no product deduplication. Divide by H_N=C_N N/log^2 N; add global small P o(H_N) from section1:
 limsup P_N/H_N <= D0 * limsup sum_(label) 1/B.
Use V27 PS08-11 finite reciprocal interval cover: for a band x<y_anchor,
 sum 1/(B_old*q) limsup <= (log(1/eta))^(old rank) Lmax*(y_anchor-x)/(eta*rmin^2).
For proper affine wall with coordinate coefficient a_j!=0, fiber width<=2h/|a_j|, hence analogous O(h) by reciprocal PNT. This is VP14 and VP20 conditional only on original reciprocal-prime limits, source singular series normalization and compact positive geometry; no F041/F043, F023/F037, H248, K0 or positive U for these coarse boundary payments. Unit residual included in sieve (r=1 is allowed), small output handled globally. If a boundary chart lacks positive residual floor, cannot use this proof; V27 PS05 supplies floor for actual stated V26 cases, separately verify every descendant input. Structural constant knot never discarded. For a source masked count, positive upper <= literal count when source mask only removes terms; where converting an identity with different masks, retain separate literal/source error proof.

## 5. Exact scope and remaining real leaves
V27 generic eventually_marked_products_le_compact_upper remains needed for sharp positive W1/W2 and switched n48 bounds; V28's D0 is intentionally coarse and cannot substitute K0 or the W action costs. No assertion that arbitrary geometric PP is licensed. VP25 actual signed upper/lower modified sieve leaf, F041/F043 actual distribution and same-rho F023/F037 sharp U remain OPEN. V9 SP11/SP18/SP21/SP23, V12 whole-box capacity, V13 normalization, V19 causal certificate and V24 checker remain separate. V28 is local to the source-sanctioned classical boundary strip payment, not expansion of mainline B spectral target. V26 closed-endpoint and variable-profile estimates now need only those real fixed-anchor count estimates plus this local boundary lemma. No claim the whole F086 design is frozen.

## 6. Atomic proof construction (each row one output)
| ID | Direct inputs | Output |
|---|---|---|
| CS01 | fixed positive floors, c definition | y below cutoff/marked primes, X>=N^ell |
| CS02 | B invertible mod p, even N | exact 1/2 forbidden residue count and 0<g(p)<1 |
| CS03 | CRT, squarefree d | nu(d), arithmetic interval error <=nu(d) |
| CS04 | floor of marked primes, product divides N-P | bounded ordered label count per P |
| CS05 | CS04, P<=y, H_N lower | small output o(H_N) |
| CS06 | D divisor-closed, finite Mobius sum | inversion for lambda and z |
| CS07 | mu^2=1, CS06 | lambda1=1 |
| CS08 | survivor predicate, CS07 | squared weight majorant |
| CS09 | multiplicative g, h | lcm quadratic diagonal identity |
| CS10 | CS06/09, G definition | quadratic J=1/G |
| CS11 | absolute inversion, nu(d)>=1 | |lambda_d|<=d |
| CS12 | CS03/08/10/11, finite pair count | X/G+R^6 |
| CS13 | finite Euler expansion | divisor probability and prime marginal g(p) |
| CS14 | factorial prime multiplicity, harmonic log | sum log p/p<=2log y |
| CS15 | CS13/14, log y=log R/8 | G>=Z/2 |
| CS16 | local factor inequalities | Z lower by squared harmonic Euler product times divisor factors |
| CS17 | finite geometric expansion or monotone finite truncations, harmonic sum | Euler product>=log y |
| CS18 | exact original singular series Euler factors (source bind) | divisor factor >=C_*/(2 C_N) |
| CS19 | CS15-18 | G>=C_* log^2 y/(4 C_N) |
| CS20 | CS12/19, X>=N^ell, 6c<=3ell/8 | uniform coarse actual count bound |
| CS21 | V27 reciprocal band/wall mass, CS05/20 | VP14/VP20 absolute strip payments |
| CS22 | CS21, V26 VP15–24, actual fixed anchor estimates | variable-profile transport with no enhanced PP for strips |
| CS23 | original signed real leaves and sharp U, CS22, V7/V25 | actual generation licence (OPEN) |

CS01–17,19–20 elementary proof given; CS18 exact source normalization, CS21 reciprocal PNT and geometric source binding pending. CS22 still needs fixed-anchor estimates; CS23 is genuine open proof design. No new Lean code, no numerical replay, no axioms/sorry/admit/native_decide/unsafe. No kernel acceptance. F086 DESIGN_OPEN, construction LOCKED.