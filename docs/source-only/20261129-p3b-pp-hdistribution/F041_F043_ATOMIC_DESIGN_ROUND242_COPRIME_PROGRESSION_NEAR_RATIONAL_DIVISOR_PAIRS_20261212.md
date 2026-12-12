# R242 — coprime-part W3 progression completion and large double-divisor near-rational pair payment

Baseline 4a5c9df0e60874ae3d8bd19e91f0b7cc8c957176 (R241), branch compared identical. DESIGN ONLY. Preserve frozen 1106, literal rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. Reuse R241 A01-A02 original progression and conditional mean, original registered complete Kloosterman Weil bound, R226 fixed divisor moments, R232-R241 direct presieve and exact centered pair carrier. No new external theorem or axiom, production Lean edit, compilation, kernel replay, acceptance or occupied census.

## A01 Split the actual progression modulus by the prime support of its original step

Use exactly R241 A01 original W3 at fixed f,n1,r2,s2, actual c=n1*r2*s2, original n2 congruence n2=n1 mod df, actual r1 and n2 unit c, original full h,s vector. Let a0 be original nonzero phase, g0=gcd(abs(a0*f),c), M=c/g0>1, g1=gcd(M,abs(df)), P=M/g1, L=U/(dF). Original exceptional M=1 already handled R222. Nonempty original carrier has n1 unit df since n2 unit c. Preserve R241 extra unit-mask Mobius expansion over j composed of primes of c absent from M, n2=j*u, with j unit M; terms gcd(j,df)>1 empty. Original u progression u=u0+df*v and actual interval length O(L) unchanged, original u unit M. Original signed nonzero determinant k=h1*s1-h2*s2, z0=s1*s2 unit c, phase coefficient A=(a0*f/g0)*k*inv(z0*r1*j) mod M, hence gcd(A,T)=gcd(k,T) for every T|M. No h,s,n2,r1-dependent artificial deletion.

Define B=M_parallel=prod_(p|df) p^v_p(M), G=M_perp=M/B, gcd(B,G)=1. Then g1|B, P_B=B/g1 and P=P_B*G, gcd(P_B,G)=1. Consider the exact unnormalized nonzero progression Fourier completion at frequency h mod P. R241 A01 identifies it, up to unit scalar, with
 S_class(A,T;M)=sum_(u mod M,unit M,u=u0 mod g1) e_M(A inv(u)+T u)
 for some T modulo M, since (df/g1,P)=1. Apply elementary CRT factorization of additive characters and unit residues at M=B*G. The class u=u0 mod g1 is solely on B; thus
 S_class = [sum_(u_B mod B,unit B,u_B=u0 mod g1) e_B(inv(G)*(A inv(u_B)+T u_B))]
          * S(A inv(B),T inv(B);G).
For modulus 1 take the singleton factor 1, with all displayed inverses on the other actual modulus. First factor has exactly P_B candidates before unit selection, so absolute <=P_B. On G use only the original registered Weil bound for ordinary complete Kloosterman sum, giving <=tau(G)*sqrt(G*gcd(A,G,T))<=tau(G)*sqrt(G*gcd(k,G)). This is a literal factorization of the actual restricted complete sum, not an independence assumption on incomplete progression residues. Hence
 |S_class(A,T;M)| <= x^eps P_B sqrt(G*gcd(k,G)).
The alternative full-M bound from R241 is <=x^eps sqrt(M*gcd(k,M)). Both hold on every actual completion frequency; choose the better after summing original determinant weights. The zero completion is still treated by the exact conditional Ramanujan mean of R241, bounded by tau(M)*gcd(k,P)/P, not substituted by a full-unit mean. Finite interval Fourier nonzero l1 O(log(2P)) and sum over original extra-mask j cost selectable subpower as in R241. Therefore
 |sum_(actual n2 progression,unit c) e_M((a0*f/g0)*k*inv(z0*r1*n2))|
 <=x^eps [L*gcd(k,P)/P + min(sqrt(M*gcd(k,M)), P_B sqrt(G*gcd(k,G)))].
If P=1, the actual nonzero Fourier part is empty, so the stated upper bound remains valid but not sharp. All integer phases have their original signs and unit masks.

## A02 Optional exact local frequency support on the prime-power constrained part

If B|g1^2, then on the actual class u=u0+g1*v mod B, 0<=v<P_B, all u are unit B if u0 unit B (g1 contains every prime of B), otherwise none. Inverse expansion is exact modulo B:
 inv(u0+g1*v)=inv(u0)-g1*v*inv(u0)^2 mod B
 because B|g1^2. Insert into the B factor of A01. Its phase is a fixed unit phase times e_(P_B)(inv(G)*(T-A inv(u0)^2)*v). By finite orthogonality, the B factor vanishes unless
 T=A inv(u0)^2 mod P_B,
 in which case its absolute value is P_B. This is an exact local frequency condition (automatic if P_B=1), not a global Kloosterman cancellation theorem. It can be retained in future actual completion-frequency averaging. No uniform extra saving is claimed solely from this condition: the allowed frequency class may include small frequencies. In the squarefree M case B=g1, P_B=1 and G=P, so A01 gives nonzero completion cost sqrt(P*gcd(k,P)), a true gain relative to sqrt(M*gcd(k,M)) if g1 large. More generally P_B sqrt(G)=sqrt(M)*sqrt(B)/g1 improves full-M absolute scale if g1>sqrt(B). This is a sufficient local structural criterion, not a claim all original M have this prime-power pattern.

## A03 Return the stronger progression completion to original W3

R241 A02 proves for T=M,P,G and eta=1 or 1/2 the genuine determinant sum over actual nonzero h,s tuples is
 sum gcd(k,T)^eta <=x^eps H^2 S^2,
 using nonzero k divisible by v count <=x^eps H^2 S^2/v and divisor subpower. For k=0 original diagonal has <=x^eps HS tuples. Thus summing either completion bound of A01 over all nonzero k with original bounded weights, then over actual r1~R, gives
 sum_(actual n2,r1) |I(n2*r1)|^2
 <=x^eps LR S^2 [H/S + H^2(1/P+Delta(M,df)/L)],
 Delta(M,df)=min(sqrt(M),P_B sqrt(G)).
The old independent r1-completion R241 still gives x^eps LR S^2 [H/S+H^2(1/M+sqrt(M)/R)]. Take the better on the SAME actual positive outer block. The new sufficient gate is
 H/S + H^2 min(1/P+Delta(M,df)/L, 1/M+sqrt(M)/R) <= x^(-4sigma).
On outer selections depending only on f,n1,r2,s2 this pays W3_selected<=x^eps Wstar/d*x^(-4sigma), with Wstar=U^2 R^2 S^3, by the exact original outer count O(F U R S) and L=U/(dF). The full inner vector must remain independent of n2,r1 at fixed outer variables. R240 character mean-square is an alternative separate route; do not multiply gains. The squarefree example Delta=sqrt(P) is a real structural improvement on R241; no assertion of occupancy or uniform strict saving. In particular at generic M coprime to df one has B=g1=1, Delta=sqrt(M), so no new gain on the hardest nonzero frequency. Need genuine signed joint averaging there or exact locked same-family provider. Original fixed E2/E3 return losses still must match before actual formula acceptance.

## B01 Exact large internal divisor carrier and fixed-divisor weight bound

Use exactly R239-R241 original full positive q square before pair expansion, original one-free occupied owner and literal normalized complement tuples, n,n'~X<=O(sqrt N), rough squarefree and unit N after R231 charged deletion, disjoint n,n' after R238, original physical Q>=const*N^.52 up to O(N^.6), K comparable to N/Q, actual q unit Nnn', original t,t' nonzero signed |t|,|t'|<=K, w=N+tq,w'=N+t'q positive <=C0 N. All original owner intervals and rough masks B_z(w)B_z(w') retained. Original r|n,r'|n', internal a|r,a'|r', both >1, original centered factors [1_(a|w)-1/phi(a)] and [1_(a'|w')-1/phi(a')], original signed coefficient mu(r/a)mu(r'/a') aa'/(nn') times original tuple weights. Only for positive absolute bounds may masks be dropped. Keep any further actual selected pair restriction. Unlike R239-R241 conditional CRT cancellation, this round bounds absolute individual terms, so it permits arbitrary additional restrictions on original pairs (not arbitrary new coefficients).

Fix desired A>0 and let A0 be the R241 asymmetric cutoff K/[(1+B_N)log^B(2N)] after adequate original gap schedule, so A0=K*N^(-o(1)). The a<=A0 or a'<=A0 sectors are separately paid on their exact compatible pair carrier by R241. Consider remaining a,a'>A0 (thus K/a,K/a'<=N^o(1)). This round needs only the property a,a'>K*N^(-o(1)); no summation over Brun divisors in the new estimate. For any fixed integer a>1, the absolute original weight sum on all n,r and original complement tuples with a|r|n is bounded by
 W(a)=sum_(n~X,a|n) M(n) tau(n) a/n <=N^eps
 for any selectable eps, since M(n)<=C log^k N tau(n)^s with fixed k,s, and n=a*u ranges over a positive dyadic interval u~X/a, so sum_u 1/u<=O(1) on nonempty support. This bound retains all actual tuple multiplicities; n,a polynomial-sized and divisor subpower uniform. It is used ONLY in a fixed-power reserve below, not as a log-critical pointwise bound. The same W(a') bound on the other side. Dropping q,t and owner restrictions in this weight envelope is permissible because it upper bounds the absolute individual sums. No artificial independent signed coefficient is substituted.

## B02 Absolute count at a fixed large internal divisor pair

Fix a,a'>A0 on the actual disjoint complement carrier, so a,a' coprime and unit N. Keep original q~Q, q unit Nnn' and t,t' unit n,n' on hits; drop extra masks only for upper counting. For the uncentered double hit, at each fixed t unit a the first congruence q=-N inv(t) mod a restricts actual q to one residue class. Because a<=O(X)<=O(sqrt N) and Q>=const*N^.52, #q<=O(1+Q/a)=O(Q/a) on actual containing interval. At each such q unit a', second hit t'=-N inv(q) mod a' has O(1+K/a') actual signed t' in [-K,K]. First t has O(K) choices. Thus the number of actual double hits is <=C K Q/a*(1+K/a'), with all rough and owner restrictions only decreasing it. This is also the count of lattice points with actual integer q in its original range, not a relaxation to all real q. The same bound covers the absolute sum of the THREE other centered expansion terms up to selectable subpower:
- first hit times 1/phi(a'): at most C K Q/a * K/phi(a') <=N^eps K Q/a*(1+K/a');
- second hit times 1/phi(a): at each q unit a' count O(1+K/a') t' hits and O(K) t with weight 1/phi(a), yielding <=N^eps Q K/a*(1+K/a');
- pure mean product: O(Q K^2/(phi(a)phi(a'))) <=N^eps Q K/a*(1+K/a').
The factors 1/phi(a)<=N^eps/a follow from elementary original divisor/totient bounds. All four terms have the exact same actual base unit and rough/owner domain before enlarging their absolute counts; no independence assumption. Hence with B01 weight sums, the total absolute individual centered pair contribution for fixed a,a' is
 <=N^eps (K Q/a)(1+K/a') <=N^eps K Q/a,
 after absorbing the subpower K/a' factor into selectable eps. This statement uses Q>=N^.52 and a<=O(sqrt N), and both divisors large enough that K/a' subpower. It has no new Brun expansion loss. By symmetry can replace a in denominator by max(a,a') using the smaller of the two counting estimates (both K/a and K/a' subpower). No claim of a generic global small bound: summing all a,a' up to X still costs too much.

## B03 Near-rational (small integer linear combination) sector at large double-divisor product

Let J,V>=1 be parameters bounded by fixed powers of N. Select actual distinct coprime large internal divisor pairs a,a'>A0 for which there exist integers 1<=u,v<=J such that
 0<=|u*a-v*a'|<=V.
This condition is on internal divisor integers only; it can be applied even when a*a'~N and the original external r,r' are completely primitive. When J<min(a,a'), exact equality u*a=v*a' is impossible since gcd(a,a')=1 implies a|v and a'|u. No use of divisors of zero needed even if equality is allowed in the positive counting. For fixed a,u,v, the actual positive a' lie in one interval of real length 2V/v, hence at most O(1+V/v)<=O(V) integers. Thus for each a the number of selected a' is <=C J^2 V by positive union, irrespective of multiple representations (overcount allowed in absolute upper bound). More sharply sum_(u,v<=J)(1+V/v)<=C(J^2+J V log(2J)), by harmonic summation. Use the sharper count, call it Lpair=J^2+J V log(2J).

Sum B02 over all actual a,a' with this selection, use sum_(1<a<=C X) 1/a<=C log(2N), and include outer Q from Cauchy:
 Q*sum_(actual selected individual centered pair terms)|terms|
 <= N^eps Q^2 K * Lpair
 <= N^(2+eps) Lpair/K
 since Q K comparable to N. Fixed log absorbed in selectable eps. If for any fixed delta>0 the actual scale satisfies
 J^2+J V log(2J) <= K N^(-delta),
 then this whole selected pair sector has strict fixed power reserve, hence arbitrary fixed squared log accuracy. In particular J=1 gives |a-a'|<=K N^(-delta) at arbitrary squared log accuracy, without any restriction a*a'<=Q. Example Q=N^.6, K~N^.4, a,a'~N^.5, J=N^.03,V=N^.30: Lpair<=N^(.33+o(1)), leaving strict margin. These are scale examples only, not actual occupied row census. This is a genuine absolute estimate on the exact original centered pair, not on a fabricated count of uncentered double hits alone. It applies with previously charged support masks intact. Do not multiply with R239 small-product or R241 asymmetric gains; if combining them assign disjoint sectors or use upper bounds on a union with no double credit. No assertion of generic coprime large divisor cancellation.

## B04 Limitation and the actual lattice relation still required

For double hit, let v1=w/a and v2=w'/a' be positive integers, exact original physical and owner intervals. Eliminating original q yields
 t'*a*v1-t*a'*v2=N*(t'-t).
Conversely this identity and one exact integer q=(a*v1-N)/t on the original shell, with all original unit/rough/owner masks, imply the other hit. The new B03 payment concerns near-rational a/a' with small numerator/denominator, not automatically a small lattice determinant of the full product variables t'*a*v1 and t*a'*v2. At generic a,a'~sqrt N there is no proof that all ratios admit an approximation within B03's simultaneous J,V budget. In particular generic Dirichlet rational approximation alone gives error |u*a-v*a'| of order X/J, so J*V can be order X, larger than K at high Q. Do not claim coverage from that approximation. Remaining far-rational double-hit minus true rough mean from R240, with actual disjoint support and original centered weights, still requires a new signed correlation estimate. No complete raw hTail, no-free/multishort and all actual owner consumers covered. No new rank.

## Terminal

A01-A03 factor the exact original W3 progression completion into the step-supported part and its coprime part, derive exact prime-power frequency vanishing and a refined full-inner-square gate. B01-B03 pay large internal divisor pairs having a small bounded integer linear combination, with all four centered terms and no Brun expansion, B04 records the noncoverage of generic lattice endpoint. Generic F041 maximal-scale nonzero reciprocal completion / eight-field same-family provider, F043 generic disjoint large-divisor signed double-hit correlation and exhaustive actual consumers/raw hTail remain OPEN. Full87 prior record 27408/32768 not re-censused; construction_ready=false. No new external theorem/axiom, production Lean edit, compilation, kernel replay or acceptance. A/C/G19 untouched.
