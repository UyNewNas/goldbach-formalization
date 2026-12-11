# R160 — shifted slot Gram via ordinary Weil and mixed-order high-rank character payment

Baseline 1779a68af643acd10a9d84e9973bc012eaf074d1 (R159), R158/R157/R156/R155/R154/R142/R143/R133. DESIGN ONLY. Preserve frozen 1106, actual rho, S1/S2, hTail, four NumericGates and eight ClassicalInputs. No new external theorem/axiom, Lean edit or acceptance.

## A01 Exact shifted Gram on one prime, including every frequency
For an odd prime p and unit a,c, use R159 F_a(z)=p^-1/2 K(1,a*z;p), defined also at z=0. With e_p(t)=exp(2pi i t/p), the exact Fourier expansion is
 F_a(z)=p^-1/2 sum_{h mod p,h!=0} e_p(a/h+h*z),
 by the bijection h=a/t in the defining Kloosterman sum. Define the normalized shifted Gram
 G_p(a,c;r)=p^-1 sum_{z mod p} F_a(z) conj(F_c(z)) e_p(r*z).
Orthogonality forces h'=h+r, giving exactly
 G_p(a,c;r)=p^-1 sum_{h !=0,-r} e_p(a/h-c/(h+r)).
For r=0 this is (p-1)/p if a=c, -1/p otherwise. For r!=0, set w=(h+r)/h, a bijection from the allowed h to w!=0,1. Then a/h-c/(h+r)=(a*w+c/w-a-c)/r. Hence
 G_p(a,c;r)=p^-1 [ e_p(-(a+c)/r) K(a/r,c/r;p) -1 ].
Both Kloosterman indices are units. The already registered ordinary Weil bound gives |G_p(a,c;r)|<=(2 sqrt(p)+1)/p. No general rational-function Weil theorem is required. Restricting z to units subtracts exactly F_a(0)conj(F_c(0))/p=1/p^2, since F_a(0)=-1/sqrt(p). Denote this normalized unit-restricted quantity G_p^*(a,c;r). For all r, if a!=c, |G_p^*|<=C/sqrt(p); for arbitrary a,c the uniform bound is O(1) (and when r!=0 the stronger O(1/sqrt(p)) holds even for a=c). All normalizations here are by p, not p-1.

## A02 CRT and actual real-frequency transfer on one slot period
Retain R157/R159 primitive slot ell=p*q with distinct odd primes, fixed outer data, fixed k unit mod ell, y unit mod ell. The local actual normalized slot factors are F_{a_p}(y mod p) and F_{a_q}(y mod q) with a_p=k*beta*(b*q)^(-2) mod p and a_q=k*beta*(b*p)^(-2) mod q, for fixed unit beta at ell. This follows by the CRT inverse scaling and unit k in the first local Kloosterman index. For b' use c_p,c_q. For integer shift R modulo ell, the normalized shifted Gram on one full period with unit mask factors exactly as G_p^*(a_p,c_p;R*inv(q)) G_q^*(a_q,c_q;R*inv(p)). Thus for EVERY integer R its absolute value is at most
 C / sqrt(m),
 m=product of slot primes at which a_p!=c_p (empty product 1).
Equivalently a_p=c_p iff b'≡±b mod p, and likewise at q. If at both primes the squared residue parameters differ, the bound is O(ell^-1/2). If at just one they differ, it is O(p^-1/2) for that prime.

For any consecutive interval J of at most ell integers, embed it in one complete interval of length ell. Write y=y0+j, 0<=j<ell, and expand 1_J(y)e(theta*y) on the ell discrete Fourier modes in j, with arbitrary real theta (actual theta may depend on b,b',t,t',xi). The normalized coefficient absolute sum is O(log(2ell)): geometric sums bounded by min(1,C/(ell*||theta-R/ell||)), and at most a bounded number of residues per distance bin of width 1/ell around the real center. Translation of y0 only multiplies by phases, and CRT slot factors and unit mask are periodic. Therefore
 |sum_{y in J,(y,ell)=1} e(theta*y) L_ell^(b)(k,y) conj(L_ell^(b')(k,y))|
 <= C ell log(2ell)/sqrt(m).
For length Y>ell, partition into O(1+Y/ell) such intervals; the bound is C(Y+ell)log(2ell)/sqrt(m). All real frequencies retained, not rounded. This is a true shifted/real-frequency pair estimate for the actual slot functions, including same squared parameter at one or both primes. It does not allow arbitrary y-dependent masks (only interval and common unit mask here); for such masks a separate Fourier L1 is needed.

## A03 Explicit use on sparse real-frequency lanes, and failure of naive full expansion
For a fixed unit k and a common y interval of length O(ell), choose a set of M lanes indexed by distinct squared slot parameter pairs (at most one chosen lane per pair), each with arbitrary real frequency omega_i and constant coefficient u_i at fixed k,xi. Let F_i(y) be the actual product slot factor for that pair. By A02 and Weil on the diagonal, the absolute row sum of the Gram matrix normalized by ell is
 <= C log(2ell) [1+M/sqrt(ell)+M_p/sqrt(q)+M_q/sqrt(p)],
 where M_p,M_q are the maximum numbers of OTHER lanes sharing the local squared parameter at p or q. Sharing both is excluded by construction. Use symmetry and 2|u_i u_j|<=|u_i|^2+|u_j|^2 to obtain
 sum_{y in J,(y,ell)=1}|sum_i u_i e(omega_i*y) F_i(y)|^2
 <= C ell log(2ell) [1+M/sqrt(ell)+M_p/sqrt(q)+M_q/sqrt(p)] sum_i |u_i|^2.
This is the desired type of weighted slot Gram estimate on a restricted sparse lane family, not the full dense spectrum. In particular M<=sqrt(ell), M_p<=sqrt(q), M_q<=sqrt(p) suffice for only logarithmic loss, and there is no requirement that the real omega_i be equal. The coefficients may depend on k and xi, but must be independent of y. For an interval with Y comparable to ell the normalization is comparable to its length; for short Y the ell factor is retained.

In the actual b Fourier expansion R159 A01, each lane (b,t) has coefficient lambda_b*b^-1/2 e((theta_b+t*inv(ell)/b)*k) and real y frequency phi_b+beta_b*inv(ell)*inv(t)/b. Thus A02 applies directly to every lane pair at fixed unit k, with actual phases. However there are O(D^2) lanes in the full b interval and many repeated squared slot parameters. Taking absolute values for all pairs, even for the generic distinct-b parameter pairs, yields per-b,b' envelope O((Y+ell)log(ell)*sqrt(bb')/sqrt(ell)), which is not a saving over the trivial O(Y) normalized pair bound at nominal D=.401955995, sqrt(ell) exponent .196084005, Y~ell. The b-only sum of coefficients in each factor costs sqrt(b). The Gram inequality for sparse distinct lanes does NOT cover the full family by summing independent block norms without the cross terms. The actual missing estimate is signed cancellation across the b-only lane frequencies and local Kloosterman phases jointly, or a valid compression to sparse lanes with a controlled residual. No W4/G3/A10/A14/A19/A21 closure. The nonunit k or y strata and nonrectangular original masks remain separate.

## B01 Hybrid primitive large sieve with one twisted conductor factor
Use the actual R133/R142/R149 Full87 cluster, N=2^D0>4, k0=32768, primes P_N=(N^t1,N^u1), actual labelled prime pairs and smooth weight V. Retain exact bounded coefficient w(d)=d*lambda_d. Work with the primitive centered-factor representation, replacing the additive one only by the already paid R143 error on whole ranks/whole conductors. For rank r, its primitive expression is
 sum_{d rank r} w(d)/phi(d) sum_{chi primitive mod d} conj(chi(N)) sum_{actual t} V(t) chi(m).
This equality to the additive E_r is up to O(N^(1-t1)); do not claim the additive-to-primitive conversion for an arbitrary character-level subset. Subsets are taken AFTER the exact primitive rank expansion, with the total conversion error retained once.

Split d=d1*d2 into coprime squarefree factors from P_N of fixed ranks a,b with a+b=r, a>=1. For a fixed d2 and primitive chi2 mod d2, CRT writes chi=chi1*chi2, with chi1 primitive mod d1. In each original dyadic prime box U,V0 the fixed chi2 twists the independent prime-coordinate coefficients by chi2(p0), chi2(p1), extended by zero at nonunits. These have absolute values at most 1 and factor exactly in the product. The actual four-wall positive interval mixture R142 is unchanged and the row-dependent interval source theorem permits arbitrary complex coefficients. Thus R142 B03 with d1 shell D1 gives the bound on the ABSOLUTE primitive mean over d1,chi1 for the twisted pair
 sum_{d1~D1} 1/phi(d1) sum_{chi1 primitive} |sum_t V(t) chi2(m) chi1(m)|
 <= C log^C N [UV0/D1+U sqrt(V0)+V0 sqrt(U)+D1 sqrt(UV0)].
Uniform in d2,chi2, the coprimality condition gcd(d1,d2)=1 and arbitrary selected d1,chi1 subsets (all terms of this upper bound are nonnegative). Original |w(d)| bounded, chi2(N) norm one. Since U,V0>=N^a_geom/2 for fixed original positive geometry exponent a_geom, UV0<=CN, and D1 between constant multiples of N^(a*t1),N^(a*u1), summing boxes/shells gives
 <= C log^C N N^(1-delta_a), delta_a=min(a*t1,a_geom/2,1/2-a*u1)
 whenever a*u1<1/2. Use a strict smaller reserve if absorbing logs. This is precisely the registered low-rank absolute primitive sieve but now on the true twisted prime-pair weight. No independence of chi1 and chi2 asserted.

## B02 Genuine payment of mixed-order high-rank character subfamilies
For each fixed rank r>27408, take a=27408 and b=r-a. Select primitive characters mod d whose local components have order <=L=(log N)^B at AT LEAST b primes dividing d, for any fixed B>=0 (integer floor and minimum 1 understood). Assign each selected (d,chi) uniquely to d2 consisting of the first b such primes in increasing order, with chi2 its restriction; d1 is the remaining factor, chi1 arbitrary primitive there. This is a disjoint exact reindexing, not an overcount; even if the assignment imposes further chi1 conditions, the ABSOLUTE mean in B01 may drop these for an upper bound. The exact w(d) is not changed to a product of separate weights.
For each d2 there are at most L^(2b) choices of chi2 by local cyclic character counting R155; the fixed-rank reciprocal mass satisfies
 sum_{d2 rank b} 1/phi(d2)<= (sum_{p in P_N}1/(p-1))^b/b! = O(1)
 by R133/R138. Apply B01 uniformly for each fixed d2,chi2, multiply by the remaining 1/phi(d2) and sum. Since a*u1<1/2 by R142, delta_a>0. Therefore the entire selected high-rank primitive expression is
 O(log^(C+2Bb) N * N^(1-delta_a))=O_A(N/log^A N).
No exceptional-character or short-block assumption is needed: the result applies to the entire actual prime-pair measure on the primitive character side. It pays far more than R155's condition that all or nearly all local factors have bounded order. At r=27409 it suffices that just ONE local component has order <=polylog(N); at r=32768 it suffices that 5360 of 32768 local components do. All other 27408 local components may be arbitrary nonprincipal characters, not sparse in number. These are selected primitive subfamilies; no whole high rank is claimed paid.

More generally for any 1<=a<=27408 and b=r-a, replace the polylog restriction on chi2 by ANY specified family of at most C N^gamma characters per d2, with 0<=gamma<delta_a, and select modes admitting at least one such split. Assign a canonical valid d2; apply the same positive absolute upper bound and reciprocal sum. This yields O(N^(1-delta_a+gamma) log^C N) and all-log payment. The family must be specified in terms of d2,chi2 (not arbitrary hidden prime-pair weights). This is a legitimate mixed large-sieve gain using both factors of the actual conductor without adding a new external theorem.

## B03 Remaining generic family, no false density claim
For p in P_N the proportion of local characters of order <=polylog(N) is at most L^2/(p-2), tending to zero by a power (fixed rank). Thus the paid mixed-order family, despite allowing a large unrestricted factor, is not shown to contain the bulk of modes. The remaining modes have fewer than r-27408 low-order components. R154 short/exceptional and R155 sparse long character payments may be reconciled by starting from the exact primitive rank expansion and partitioning selected families before applying the bounds; do not subtract an arbitrary mask from the full short-block signed sum and assume it remains paid. B02 itself is absolute after summing the actual prime pairs in the whole smooth weight, not an arbitrary row/prime-tuple mask. No generic high-rank signed estimate or other F043 consumers inferred. Paid full-rank count remains 27408.

## Status
A01-A02 give exact shifted slot Gram reduction to registered ordinary Weil, with real-frequency interval transfer; A03 supplies a sparse weighted Gram estimate and explicitly identifies why dense lane expansion is not covered. B01-B02 pay a new mixed-order primitive character family on the whole actual high-rank cluster by twisting the already registered low-rank source, retaining literal coefficients. F041 true dense joint cancellation and W4/G3/A10/A14/A19/A21, F043 generic superhalf bulk/nonclustered complement/P01/P13/P57/P62 remain OPEN. No external theorem/axiom, Lean edits, compilation, kernel replay or accepted formula. construction_ready=false.
