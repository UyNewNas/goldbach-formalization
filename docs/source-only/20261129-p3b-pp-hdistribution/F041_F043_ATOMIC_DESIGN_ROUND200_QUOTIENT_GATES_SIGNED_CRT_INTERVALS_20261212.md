# R200 — second quotient and first quotient divisor gates; signed-interval CRT completion on the localized square

Baseline d41e00cb55a8ad5df751ab4a67bb48f75407850b (R199); branch compare identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem or axiom, Lean edit or acceptance. This round derives actual quotient counts and a uniform incomplete determinant estimate after primitive inclusion-exclusion. Neither dense signed complement is proved.

## A01 Direct small-second-quotient payment on the original W2

Keep R192-R199 original W2 at fixed d, xi, original class and endpoints, q=q_f=(n1-n2)/(d*f) integral in [q0,q1], q0~Q, nonzero signed f~F, n_i~U,r_i~R,s_i~S, n1!=n2. Write z=r1*s1, v=r2*s2, c=n1*v, C=URS, G=gcd(abs(mathfrak a*f),c), m=c/G>1. The actual centered inverse integer t is a nonzero unit mod m with |t|<=C_const C/G. Preserve all original coprimalities, true bounded coefficients and the whole fixed signed h interval, H<=x^eps H0, H0=Q R^2 S^2/V, x=UV, H<=S on the stated original geometry. The genuine outside coefficient is <=C_const/(Q R^2 S^2). R198 paid both P=0 and P'=0 separately. On the remaining sector use R199's exact nonzero quotient integers k,l:
 G*d*q*z*t+mathfrak a=n1*k,
 G*z*t-f*k=v*l,
 n2*k-mathfrak a=d*q*v*l.
No converse extension of original unit or support constraints is assumed.

Select the entire region 0<|l|<=L2 with L2>=1. For each fixed actual q,f,v,l, the last identity implies n2 divides the nonzero integer mathfrak a+d*q*v*l (nonzero because n2*k!=0). At most x^eps possible n2; determine k by the same identity and n1 by the true q relation. For each G|abs(mathfrak a*f), at most x^eps possible G, the second identity determines the nonzero product z*t=(f*k+v*l)/G. The nonzero integer has at most x^eps signed divisor factorizations z,t. Count the actual ordered r1,s1 and r2,s2 factorizations by the fixed divisor bound, and retain the genuine original constraints as further restrictions. All integers here have polynomial size, and no sparse coefficient hypothesis is used.

Sum at most O(Q) q, O(F) f, O(RS) v, O(L2) nonzero signed l, and bound each full actual h sum by C H. Insert the actual outside coefficient. This proves
 |W2_small_l| <= x^eps F L2 H/(R S).
Relative to U^2/(dQ), since F<=C U/(dQ) by the original nonzero difference condition, its ratio is <=x^eps L2 H/(U R S)<=x^eps L2 Q R S/x.
Thus a sufficient gate for the whole selected region is
 L2 <= [x/(Q R S)] x^(-delta), delta=sigma+5kappa.
The threshold is internal and may be rounded; when below one the selected region is empty. Restore the source Wbare logarithm and phase variation x^(5kappa+o(1)) ONCE, and the original selectable/normalization allowance x^(sigma/10). The indicated bound has strict reserve for E2-final's sigma/2. Both exact zero cases and m=1 remain separately paid as in R198/R192. This is a second quotient selection, not a product of its saving and R199's first quotient saving. One can take the complement of the R199 small-k region here to use a disjoint partition. At the central geometric scale |t|~C/(G H0), the natural order of |l| can be x/(Q R S); the displayed gate is strictly smaller. There is no assertion that the actual large-k/large-l region is empty.

## A02 Actual count at a fixed first quotient, using the original q unit restriction

Keep A01's exact carrier. The source has (n2,d*q)=1, (q,mathfrak a)=1, and d is the product of the two original smooth parts, with d<=y^2=x^o(1) from the frozen analytic appendix. For fixed q,f,G,k on the doubly nonzero sector, the last identity gives
 n2*k=mathfrak a mod d*q.
Solvability with n2 a unit forces gcd(k,d*q)=gcd(abs(mathfrak a),d*q)<=d, by (q,mathfrak a)=1. The integer n2 lies in one residue class modulo d*q/gcd(k,d*q). Hence the number of actual n2~U is <=C(1+U*gcd(k,d*q)/(d*Q)). On a nonempty original f block F>=c and F<=C U/(dQ), so U/(dQ)>=c'>0. The source d=x^o(1) absorbs the gcd loss into selectable eps, yielding <=x^eps U/(dQ) possibilities. This uses the genuine q coprimality, not an assumed uniform alpha_n on this residue.

For each such n2, the integer v*l=(n2*k-mathfrak a)/(d*q) is nonzero on the selected sector. Count its signed factorizations by x^eps, recover n1 from q,f, and then count the nonzero z*t=(f*k+v*l)/G by x^eps. Actual ordered factorizations of v,z cost x^eps as before. Thus at fixed (q,f,G,k) the total number of original tuples is <=x^eps U/(dQ). This count is valid for arbitrary original coefficient weights bounded by their literal envelope. It does not sum those weights with cancellation.

## A03 Full-h payment on the distant large-first-quotient divisor sectors

Restrict to |k|>=C0*abs(mathfrak a)/U, for a fixed C0 large enough relative to the original dyadic lower bound n1>=c U. Then |n1*k-mathfrak a|>=c' U |k|. The first exact identity implies
 G*|t| >= c'' U |k|/(d Q R S)
on the true z~RS scale. The actual complete h interval geometric bound C min(H,C/(G|t|)) is thus <=C d Q R^2 S^2/|k|, with no need to truncate the h interval or assume k small.

Fix any positive polynomial-size integer M1 independent of the individual k,n1,n2,r_i,s_i,t,l; it may depend on q,f,G and fixed outer parameters. Select ALL tuples in the distant k region for which gcd(abs(k),M1)>=T, T>=1. On the polynomially bounded k range,
 sum_selected 1/|k| <= sum_{e|M1,e>=T} sum_{0<|k|<=x^C,e|k} 1/|k|
 <=x^eps/T
by the harmonic series and elementary divisor bound. This is uniform for every actual q,f,G. Combine the same true full h bound, A02's actual per-k count, the G divisor enumeration, and the O(Q F) genuine q,f choices. With the actual outside coefficient obtain
 |W2_distant_large_gcd_k| <= x^eps U F/T <= x^eps U^2/(dQ T).
In particular T=x^delta suffices for original phase and E2 return, with strict source reserve. This is a genuine large-k sector, not the small-k condition of R199. It requires the distant condition to avoid the possible cancellation in n1*k-mathfrak a, and the chosen M1 condition may be empty on some actual classes (e.g. parts forced coprime by q). No assertion the original coefficients are concentrated in this region. The entire distant region with gcd(k,M1)<T (including gcd=1), the near-mathfrak-a/U large k region, and the large-l complement of A01 still require a real signed estimate. A01 and A03 permit further h-independent restrictions, so previously paid direct W2 regions can be removed exactly. No multiplication of overlapping gains. No full F041 W4/G3/A10/A14/A19/A21 or original same-spectrum input closure.

## B01 Uniform weighted primitive determinant sum with pair-dependent intervals

Keep R199's actual positive smooth long Cauchy square on the verified Full87 rough grouped prefix. N=2^D0>4, k0=32768, rank r=27409..32768, actual squarefree cluster d,d'~Q, c N^.49<=Q<=N^.5978, literal bounded w(d)=d*lambda_d, original cluster primes >N^t1, bounded fixed-order reciprocal symmetric sums. Actual short coefficient a_x independent of d,h is supported on positive odd x>1 with x<=C A; actual long b_y on O(B) integer points, AB<=C N, E_a<=C A,E_b<=C B, C A<Q. The actual centered conversion is paid once. Use the same nonnegative smooth W_B(y)=psi(y/B), psi fixed C-infinity compact support and >=1 on the original long interval, B>=1. Define W_hat_B(theta)=sum_y W_B(y)e(theta*y). The genuine Cauchy square after expansion has the R199 coprime determinant phase, on actual x,x' units modulo d*d':
 M=d*d', R mod M with R=inv(x) mod d, R=inv(x') mod d',
 j=h*d'-h'*d mod M, centered nonzero unit j.
The exact kernel for this pair is
 (w(d)*conj(w(d'))/M) sum_{j centered,(j,M)=1} W_hat_B(j/M) e(-N*j*R/M).
As R199, the full noncoprime and cross-nonunit physical sectors are separately paid before this carrier is used. The next result applies to any further physical pair mask independent of individual j, and also permits arbitrary interval selections of the actual determinant j for each fixed (d,d',x,x'). It estimates signed components of the SAME smooth square, not a new original discrepancy.

For each actual d,d',x,x' choose a complex multiplier U(j) on centered nonzero integers j, with sup|U|+total variation <=V0 (uniform over all these choices, V0>=1). Here total variation is the sum of absolute successive differences, including extension by zero outside the selected finite interval; for at most J0 consecutive intervals take V0=O(J0). Different pairs may use different intervals or multipliers. This is a definition of an allowed mask/weight in the exact determinant expansion, not an assumption on the original coefficient. For the Fourier weight one has sup|W_hat_B|<=C B and total variation along the whole real segment [-1/2,1/2] <=C B. Indeed its derivative is 2*pi*i sum_y y W_B(y)e(theta*y). The fixed smooth difference estimate of R199, applied to the function y W_B(y)=B*(y/B)psi(y/B), yields |W_hat'_B(theta)|<=C_M B^2(1+B||theta||)^(-M) for fixed M>=2. Integration over the segment gives O(B). Consequently the product U(j) W_hat_B(j/M) has sup plus discrete total variation <=C V0 B, uniformly on each positive or negative signed subsequence of multiples of any positive integer.

Expand the genuine primitive mask by elementary inclusion-exclusion
 1_{(j,M)=1}=sum_{k|M,k|j} mu(k).
Because d,d' are coprime, write uniquely k=k1*k2 with k1|d,k2|d', and e1=d/k1,e2=d'/k2, e=e1*e2=M/k. The retained cross-unit conditions ensure x,x' units modulo e1,e2. For the terms j=k*n the phase is e(-n*N*R/e). Let r be a centered integer representative of N*R mod e. Then exactly
 e1 | x*r-N,  e2 | x'*r-N.
These two integers are both nonzero, even for x=x' and even for negative r, because x,x' are positive odd integers >1 and N is a power of two. If e>1, r!=0 since N*R is a unit modulo e. If e=1 the only possible centered multiple of k=M is j=0, excluded throughout, so there are no terms. Abel summation of the genuine nonzero n interval, with the preceding uniform BV bound and the elementary geometric sum, gives for each actual pair and fixed k1,k2 with e>1
 |sum_{j centered nonzero,k|j} U(j) W_hat_B(j/M) e(-N*j*R/M)|
 <= C V0 B * e/|r|.
No coprimality between j and k is assumed in this expansion; inclusion-exclusion restores the exact primitive mask. For a further upper bound one may replace e/|r| by min(number of terms, e/|r|) for a single interval, but it is not needed.

## B02 Sum actual coprime conductor pairs using the two nonzero divisibility conditions

Now fix the genuine x,x' and fixed k1,k2. The possible r satisfy 0<|r|<=C Q^2/(k1*k2). For each such integer r, e1 and e2 must be divisors of the two fixed nonzero polynomial-size integers in B01, respectively. Each integer has at most N^eps possible divisors, hence at most N^eps genuine e1,e2 pairs (renaming eps); d=k1*e1,d'=k2*e2 are determined. This counts actual d,d' even if the selected intervals U(j) or other allowed masks depend on these pairs: the Abel bound is uniform. No average over a free target or an assumed residue distribution of the actual conductors is used.

After summing the absolute B01 bound over genuine d,d' with these k1,k2, use e<=C Q^2/(k1*k2) and harmonic summation in r. The result is <=N^eps V0 B Q^2/(k1*k2). Insert the original absolute bounded w(d)w(d')/M<=C/Q^2. Finally sum over possible k1,k2. They are actual squarefree cluster divisors of rank <=r, and the total reciprocal sum over ALL such divisors is bounded by a fixed constant from the actual fixed-order reciprocal symmetric sums (include k_i=1). Hence
 sum_{actual coprime d,d', x,x' units mod M} |w(d)*w(d')|/M
  * |sum_{j centered unit} U(j) W_hat_B(j/M) e(-N*j*R/M)|
 <= N^eps V0 B.
The absolute value is AFTER the signed primitive j sum for each actual conductor pair, not inside that sum. This is a genuine signed-interval completion using the true fixed-target CRT phase and both nonzero integer divisor conditions. It holds uniformly for the actual R199 near-j truncation |j|<M*N^eta/B (V0=O(1)), for its complementary signed intervals, and for other independently chosen pair-dependent interval endpoints. No deletion of an exceptional conductor family is required. The statement does not apply to an arbitrary high-variation mask of j without paying V0, or to j-dependent short arrays inside the original S_d.

In particular with U=1 or the R199 near-j interval, summing the actual a_x*conj(a_x') by triangle and multiplying E_b gives <=N^eps E_a E_b A B, using (sum|a_x|)^2<=C A E_a. On dense AB~N,E_a E_b~N, this is N^(2+eps), at the unsaved original target-square scale, rather than the Q^2 E_a E_b envelope from absolute harmonic Gram. It is NOT a strict saving; the earlier pointwise physical whole-kernel bound already gave the same unsaved scale for the full j sum. The novelty is uniformity on partial and moving determinant intervals, justified by signed j summation and divisibility rather than transferring a physical estimate to an arbitrary harmonic mask.

## B03 Actual compatibility of physical sparse pair graphs with determinant localization

On the SAME smooth coprime cross-unit carrier, select any physical graph of short integer indices x,x' whose row and column degrees are each <=L1, independent of j (the graph may depend on fixed outer grouped scales). Further deletions of individual d,d' for each x,x', or pair-dependent determinant interval masks of uniformly bounded variation V0, are permitted by B02. Sum its fixed-(x,x') bound by Schur with the actual a_x to obtain
 |E_b * selected signed quadratic-form sector| <= N^eps V0 B L1 E_a E_b.
For example choose gcd(x,x')>=T. For fixed positive x<=C A, the number of positive x'<=C A satisfying this is <=sum_{e|x,e>=T} floor(C A/e)<=N^eps A/T, with no additive unit term (if T>C A the graph is empty). Same bound in columns. This yields, on the full R199 localized near-j interval, or any fixed number of moving subintervals inside it,
 |selected square| <= N^eps V0 E_a E_b A B/T.
With AB<=C N, E_a E_b<=C N, T=N^delta0 and V0=O(1), this gives N^(2-delta0+eps), strict fixed power reserve. In particular the entire indicated large-common-short-factor sector on the actual *localized* near-det carrier is paid without assuming sparsity of the actual short coefficients. More generally a close-index graph or arbitrary fixed bounded-degree graph pays when V0 B L1<=N^(1-delta0) with the literal actual energy bound. This is not a new full-square payment of the R182 close-index graph; it explicitly proves the compatibility for signed partial determinant intervals that was missing in a naive physical-to-harmonic mask transfer. The R199 noncoprime/cross-nonunit masks depend only on d,d',x,x' and may be removed first, then use far decay and this new near-j mask in one exact partition. Other previously paid determinant/numerator masks that have high variation in j need their own checked argument; do not multiply upper bounds or automatically transfer them through x-dependent masks.

The remaining near-j coprime cross-unit short graph can have degree O(A), V0=O(1); B02 then returns only the N^2 scale and has no power/logarithmic gain. In particular the signed conductor-pair contributions at fixed x,x' have been bounded in absolute value after the j sum; their actual cancellation between different d,d',x,x' has not been proved. This is the explicit remaining core. All estimates are uniform on verified R176 rough grouped prefixes; full final Abel transfer requires every complementary additive sector to be paid. Other mixed/smooth-radical/nonclustered consumers remain open.

## Status

A01 gives a complete small-second-quotient payment; A02-A03 give actual fixed-first-quotient counts and a full-h payment on distant large-quotient divisor sectors. Dense large-quotient W2 remains open. B01-B02 establish an incomplete weighted primitive determinant estimate via exact inclusion-exclusion, smooth BV and two genuine nonzero fixed-target divisor conditions, including arbitrary pair-dependent intervals. B03 supplies compatible physical sparse-pair/large-common-short-factor payments inside the same localized near-j square. The full dense estimate still has only the unsaved N^2 envelope. Neither full F041 W4/G3/A10/A14/A19/A21 nor F043 high-rank/nonclustered/P01/P13/P57/P62 closed. Complete paid Full87 ranks remain 27408/32768. No new external theorem or axiom, Lean edits, compilation, independent kernel replay or formula acceptance. construction_ready=false.
