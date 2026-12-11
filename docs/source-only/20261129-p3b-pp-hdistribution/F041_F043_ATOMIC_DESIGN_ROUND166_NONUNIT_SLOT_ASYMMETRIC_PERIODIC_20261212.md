# R166 — full slot-nonunit absolute lane and one-prime one-periodic asymmetric model

Baseline 7a92b40a8bd4223250bf7a7f08e550e7f754a3c0 (R165), R164/R163/R161/R159/R157/R151/R150/R149/R142/R143/R133. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem or axiom, Lean edit or acceptance.

## A01 Exact local physical nonunit factors and their joint density
Retain R150/R164 actual primitive common-slot pre-cut ell=p*q for distinct odd primes p,q, gcd(b,ell)=gcd(a0*e,b*ell)=1, b~D. Both actual Fourier index k and actual numerator y are nonzero signed integers, 0<|k|<=C K and 0<|y|<=C Y. The latter is the nonzero y=h*v-h'*u branch of R124/R127, and is essential to the following no-plus-one count. No assumption K,Y>=p or q. Keep fixed actual f,G,e,slots,xi and original real reciprocal phases and CRT unit scalings. For the normalized local Kloosterman factor L_r at a slot prime r, ordinary Weil and the exact Ramanujan evaluations give
 |L_r(k,y)| <= 2 if r divides neither coordinate;
 |L_r(k,y)| = r^(-1/2) if r divides exactly one coordinate;
 |L_r(k,y)| = (r-1)/sqrt(r) <= sqrt(r) if r divides both.
Indeed the second index differs from y by a unit multiplier; a single zero gives sum over nonzero residues of a nontrivial additive character, equal to -1, and double zero gives r-1. The normalized b-factor is bounded by x^eps sqrt(gcd(k,b)) using registered ordinary Weil, without requiring k unit modulo b.

For squarefree d1,d2 dividing ell, keep the actual subset with d1|k,d2|y. Since gcd(b,d1)=1,
 sum_{0<|k|<=C K,d1|k} gcd(k,b)
 <= sum_{v|b} v * # {0<|k|<=C K : d1*v|k}
 <= C K tau(b)/d1.
The corresponding cardinality is <=C K/d1, so Cauchy gives sum sqrt(gcd(k,b))<=x^eps K/d1. Similarly the number of nonzero |y|<=C Y divisible by d2 is <=C Y/d2. Thus for any bounded physical multiplier (including actual masks and phases), the sum of the absolute normalized b-factor over this actual subset is <=x^eps K Y/(d1*d2). This is a joint bound with the b-dependent gcd, not an independent density assumption; even an empty progression is handled without an additive +1.

## A02 Entire physical nonunit-slot union, including double-zero overlaps
For each of the two slot primes choose one of its four divisibility states: neither, k-only, y-only, both. On a fixed state vector the local factor bound and the joint density of A01 give, relative to x^eps KY per b:
 - neither: factor at most 2;
 - k-only or y-only: factor r^(-1/2)/r=r^(-3/2);
 - both: factor sqrt(r)/r^2=r^(-3/2).
Use d1=product of slot primes dividing k in the chosen state, d2 likewise for y. Additional nondivisibility conditions only reduce the positive sums. These are disjoint state vectors, so summing all states except the all-unit state proves
 sum_{actual k,y : gcd(k*y,ell)>1} |L_{b ell}(k,y)| <= C x^eps KY (p^(-3/2)+q^(-3/2)).
Consequently with arbitrary bounded actual physical multipliers and after summing any actual b subset of cardinal <=C Delta,
 |S_nonunit| or its L1 envelope <= C x^eps Delta K Y (p^(-3/2)+q^(-3/2)).
The two slots' simultaneous degeneracies are included exactly once by the state partition. This result is an absolute amplitude estimate for the entire slot-nonunit physical lane, not an estimate for a signed pair-frequency axis (R152/R155) or just the double-zero sets (R151). It applies to any subsets of the centered nonzero k,y ranges and keeps arbitrary bounded masks; no completion of a mask needed. If the physical y=0 or k=0 lane is present in a different source branch, it is NOT covered by this proof; the original zero-index payments must remain separate. Nonprimitive beta/e and shared b-slot factors remain separate as well.

At nominal p,q exponent .196084005, this relative L1 saving is .2941260075 before selectable eps. Compared with the R124 nominal absolute-envelope amplitude deficit .1911430025, the arithmetic lane comparison has reserve .1029830050. This is NOT a certification of complete W4: actual coefficient modes, outer summation, scale ranges, normalization and selectable losses must match the original return. It does rigorously remove the slot-nonunit branch from the local primitive normalized L1 problem with a strong power reserve at the indicated scales. The all-unit branch retains R165's shared-one-slot and distinct-slot signed sectors. Do not combine the A02 absolute L1 bound multiplicatively with those unrelated energy envelopes, or infer arbitrary nonunit spectral cancellations from it. No W4/G3/A10/A14/A19/A21 closure.

## B01 Exact row-wise one-periodic completion with arbitrary other coordinate
Retain actual R133/R142/R149 Full87 cluster at N=2^D0>4, k0=32768, primes P_N=(N^t1,N^u1), literal w(d)=d*lambda_d, bounded uniformly. Work with the exact additive kernel
 F_r(m)=sum_{d rank r} w(d) prod_{p|d} (1_{p|m-N}-1/p)
as R143/R149. The already paid additive conversion error for actual prime pairs is retained once. Let one coordinate n run through an actual dyadic interval with U integer points up to fixed constants, with arbitrary bounded coefficient A(n). The other coordinate m lies in a row-dependent integer interval J_n of at most C V consecutive points (possibly empty), and has a bounded periodic coefficient a(m), period M with gcd(M,d)=1 for every actual d (sufficient M<N^t1). Decompose a into its residue coefficients a_j, j mod M, |a_j|<=1, and let L_{n,j}=#{m in J_n : m=j mod M}.

Fix n,j and l|d. If gcd(n,l)>1, no solutions nm=N mod l exist since gcd(N,l)=1. If gcd(n,l)=1 then there is exactly one residue m mod l satisfying the target. Along the chosen progression mod M, its progression index occupies one residue mod l by gcd(M,l)=1. Thus its exact count is
 1_{gcd(n,l)=1} (L_{n,j}/l + O(1)).
For l=1 the count is exactly L_{n,j}. No Weil or equidistribution input. The error bound is uniform in n,j,J_n, l, including short rows, unbalanced coordinate lengths and n not a unit.
The exact expansion of the rank-d kernel is sum_{l|d} mu(d/l)*(l/d)*1_{l|nm-N}. The main term in the row, for fixed n,j, equals
 L_{n,j}/d sum_{l|d,gcd(n,l)=1} mu(d/l)
 = (L_{n,j}/d) mu(d) * 1_{d|n}.
The last identity follows from product of the local factors: for p not dividing n the sum includes 1-1=0; if every p|d divides n only l=1 contributes mu(d). This main term is not replaced by a fake coprime mean. Its exact nonzero case is essential when n is an integer weight rather than a prime.
The row error is at most sum_{l|d} l/d<=C_k0 (fixed rank), times |a_j|. Summing j and the at most C U rows gives per-d bound
 |sum_n A(n) sum_{m in J_n} a(m) prod_{p|d} g_p(n*m)| <= C U M + (1/d) sum_{n:d|n} |A(n)| * #J_n.
If A(n) is the true prime indicator (including caps and any bounded additional prime-row multiplier) and r>=2, the main term is exactly zero since d is a product of >=2 distinct primes. Even if the actual prime row equals a cluster prime, its nonunit status has been handled exactly by the identity. For arbitrary n restricted to a positive dyadic interval (U,2U], # {n:d|n}<=2U/d with no plus one, and hence the main term is at most C UV/d^2. This count includes the exceptional integer product n*m=N correctly; no nonzero shifted-hit bound used in this row argument. In the actual two-prime source n*m!=N as before.

## B02 Transfer to original smooth weight without staircase approximation
Use R142's exact positive threshold mixture of the literal four smooth walls on an actual dyadic box U,V, with caps retained as independent coordinate restrictions. Each mixture component has exactly a row interval J_n in the periodic coordinate for a fixed first coordinate. The proof also works interchanging the two coordinates, since all four log-affine margins are monotone separately and intersections of their threshold intervals are again intervals. Apply B01 to each mixture component and sum with weights of total mass one. No staircase approximation, no cost from the number of threshold levels, and no assumption about uniform prime distribution.
For actual rank-r d in a shell D'<=d<2D' and bounded literal w(d), sum using reciprocal mass sum 1/d=O(1) from R133. The number of conductors in the shell is <=C D'; for the arbitrary integer-row case sum 1/d^2<=C/D'. We obtain the genuine mixed bound on this original smooth box:
 |E_{r,shell}^{A,a}| <= C (U M D' + UV/D'),
where U is the length of the NONPERIODIC coordinate, V the periodic coordinate. The second term may be omitted for the actual prime-row case r>=2. All constants uniform over whole-conductor subsets, and both ordered prime labels retained in their proper roles. This bound is on the exact additive rank representation with original literal coefficients, not an arbitrary character-level mask.

In particular for any fixed delta>0, on boxes and shells with U M D'<=C N^(1-delta), the first term is paid to all-log accuracy. The second term also has fixed power reserve because UV<=C N and D'>=N^t1/2. Summing finitely many ranks and O(log^3 N) boxes/shells preserves all-log accuracy. Uniformly across ALL original ranks D'<=N^.5978, a sufficient condition is U<=N^(.4022-gamma-delta) and M<=N^gamma, with gcd(M,d)=1. This is a real one-prime one-periodic payment on the original smooth region, not just the two-periodic model R165. It applies without requiring the periodic coordinate length to be shorter than d or the actual row length to fill a complete period. It is not a claim that every original prime box satisfies this imbalance or that it pays a whole actual prime rank.

For r=27409 with the rational upper exponent .5000030576747024 from R159, the corresponding short-side exponent may be as high as .4999969423252976-gamma-delta; for the highest rank it is .4022-gamma-delta. More generally use the actual shell inequality U M D'<=N^(1-delta) rather than these conservative outer endpoint bounds. These are sufficient upper-envelope conditions, not necessary for the true mixed discrepancy.

## B03 Exact reduction of the actual prime residual on imbalanced boxes
In the actual high-rank primitive/additive correspondence, use the exact additive rank kernel and the same smooth weight on an imbalanced box satisfying B02 with the shorter prime coordinate n. For the other prime coordinate m write P(m)=a(m)+(P(m)-a(m)) for any bounded short-periodic a satisfying B02's gates. Keep the true prime indicator P(n) unchanged. Then
 E^{P,P}_{r,shell}=E^{P,a}_{r,shell}+E^{P,P-a}_{r,shell}
 = E^{P,P-a}_{r,shell}+O_A(N/log^A N).
This removes one mixed model term directly with the TRUE short-side prime weight, improving the R165 two-periodic reduction on this designated region. It neither establishes a prime approximation nor pays the remaining centered long-prime residual. On near-balanced boxes failing the gate, B01-B02 do not give the required saving. One cannot choose a model after seeing individual row m without proving its common period and bound, and cannot extrapolate this to arbitrary sparse but nonperiodic long-side weights. A genuine joint estimate of the remaining long-prime residual is still required. The original prime-pair total 27408 complete paid rank indices stays unchanged; no nonclustered complement or other consumer is inferred.

## Status
A01-A02 give exact absolute payment-quality estimates on the nominal primitive slot-nonunit physical branch with both indices nonzero, including all overlap states and arbitrary bounded physical masks; the full W4 return and all-unit dense joint estimate remain open. B01-B03 prove all-log mixed one-prime one-periodic payment on the true smooth imbalanced boxes/shells with stated period and length gates, reducing their actual prime residual to a single long-coordinate difference. No new full F041 W4/G3/A10/A14/A19/A21 or F043 actual rank/other P01/P13/P57/P62 closure. No external theorem/axiom, Lean edits, compilation, independent kernel replay or accepted formula. construction_ready=false.
