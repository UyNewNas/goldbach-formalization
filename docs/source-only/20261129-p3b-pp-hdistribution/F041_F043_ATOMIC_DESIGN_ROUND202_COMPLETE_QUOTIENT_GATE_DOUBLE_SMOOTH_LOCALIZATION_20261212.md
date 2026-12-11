# R202 — complete first-quotient divisor gate and smooth determinant/residue double localization

Baseline 0297a6eeaa19771c400fe57c9bf7a45b23254612 (R201); branch comparison identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem or axiom, Lean edit or acceptance. This round extends a real source-level payment across its cancellation center and derives an exact log-free smooth determinant completion with an explicit density term. It does NOT prove the two dense signed estimates.

## A01 The actual congruence progression at fixed first quotient, including the cancellation center

Keep R192–R201 true original W2 at fixed d, xi, original class and endpoints, q=q_f=(n1-n2)/(d*f) integral in [q0,q1], q0~Q, signed nonzero f~F, n_i~U,r_i~R,s_i~S, n1!=n2. Let z=r1*s1,v=r2*s2,Z=RS,c=n1*v,C=UZ,G=gcd(abs(mathfrak a*f),c),m=c/G>1. The actual t is the centered nonzero unit modulo m. Preserve all original coefficient weights and unit restrictions, including (n2,d*q)=1,(q,mathfrak a)=1. The whole fixed signed h interval (at most two intervals) has H<=x^eps H0, H0=Q Z^2/V, x=UV. The actual W2 outside coefficient is <=C_const/(Q Z^2). On the doubly nonzero sector of R198 the true nonzero quotients k,l obey
 G*d*q*z*t+mathfrak a=n1*k,
 G*z*t-f*k=v*l,
 n2*k-mathfrak a=d*q*v*l.
The zero cases and m=1 retain their existing payments. No converse assertion about the original support is made.

At fixed (q,f,G,k), n2*k=mathfrak a mod d*q, and n1 differs from n2 by d*f*q. The actual unit condition on n2 and the original (q,mathfrak a)=1 imply g=gcd(abs(k),d*q)=gcd(abs(mathfrak a),d*q)<=d. Thus the actual n1 lie in a single residue class modulo d*q/g. The source d=x^o(1) on its smooth blocks. Once n1 is fixed, n2 is determined, the nonzero integer v*l=(n2*k-mathfrak a)/(d*q) has at most x^eps signed divisor factorizations, and the nonzero product z*t=(f*k+v*l)/G has at most x^eps factorizations. Actual ordered r_i,s_i factorizations have the same fixed divisor cost. All these counts are at fixed actual n1 (not just fixed k). This reuses the exact R200 carrier and does not complete the original alpha coefficients or drop their support in a signed sum.

The true full h geometric bound is
 |K_h(t/m)| <= C min(H,m/|t|)
 <= C min(H,U*d*Q*Z^2/|n1*k-mathfrak a|),
by the first quotient identity and actual c~UZ,z~Z,q~Q. The denominator is nonzero since t!=0. This estimate is valid whether or not n1*k is close to mathfrak a. For the progression n1 mod d*q/g, the signed integer n1*k-mathfrak a has spacing abs(k)*d*q/g. At most O(1) values can be nearest zero, costing O(H); after ordering the rest by absolute value, the ith distance is >=c i*abs(k)*d*Q/g. The harmonic series, on the true polynomial scales, gives the sum over actual n1 bounded by
 C H + x^eps U Z^2 g/abs(k).
Absorb g<=d=x^o(1), the fixed factorization counts and the logarithm into selectable eps. This proves a weighted count on the complete original h interval for every nonzero k, including the R200 excluded cancellation center. It makes no assumption of sign cancellation between different n1.

## A02 Pay the entire large first-quotient gcd sector, including its formerly excluded center

Fix any positive polynomial-size integer M1, independent of individual k,n1,n2,r_i,s_i,t,l,h but allowed to depend on actual q,f,G and fixed outer parameters. Select ALL actual tuples with gcd(abs(k),M1)>=T, T>=1. For |k|>=C0*abs(mathfrak a)/U use R200 A03's already proved distant estimate, which gives x^eps U^2/(dQ T). On the complementary near region 0<|k|<=K0=C0*abs(mathfrak a)/U, count actual selected k by the union over e|M1,e>=T. Nonzero signed multiples up to K0 number at most 2 K0/e, with no additive unit term. Their harmonic sum is <=C log(2+K0)/e. Therefore, uniformly for each genuine q,f,G,
 #selected near k <=x^eps K0/T,
 sum_selected near k 1/abs(k)<=x^eps/T.
If K0<1 the near sector is empty. These are positive counts on the true selected set, not an assumption that arbitrary coefficients are sparse.

Combine A01 with these two sums, enumerate the true G|abs(mathfrak a*f) at selectable divisor cost, and sum O(Q F) genuine q,f choices. The actual outside factor 1/(Q Z^2) now gives
 |W2_near,gcd| <= x^eps (F H K0/Z^2 + F U)/T.
Use the original F<=C U/(dQ) and H<=x^eps Q Z^2/V to return
 |W2_near,gcd| <= x^eps U^2/(dQ T) [1+Q*K0/x]
 <= x^eps U^2/(dQ T) [1+(Q/U)*(abs(mathfrak a)/x)].
The last bracket is bounded on the frozen medium source: Y=Q*D_smooth<=U*x^(-sigma/3), D_smooth>=1, and abs(mathfrak a)/x<=x^kappa with kappa<=sigma/100. In particular (Q/U)*abs(mathfrak a)/x<=x^(-sigma/3+kappa). On other geometry keep the literal bracket rather than assuming this source margin. The result on the ENTIRE selected first-quotient gcd region, combining the disjoint near and distant regions, is
 |W2_{gcd(abs(k),M1)>=T}| <= x^eps U^2/(dQ T).
Take T=x^(sigma+5kappa), restore the Wbare logarithm and original phase cost x^(5kappa+o(1)) ONCE, and the original selectable/normalization allowance x^(sigma/10), with strict reserve over E2-final's sigma/2. This is a real extension of R200 A03, which did not pay the cancellation center. The threshold is internal. The selection may be empty on some classes. It is not a claim that generic coprime k,l share a large factor with any fixed M1. Intersect with complements of R199/R200 small quotient and R201 shared-quotient-gcd payments if using one exact partition. No multiplicative combination of separate savings, no arbitrary h-dependent mask. The generic original large-quotient dense W2 remains open.

## A03 Additional exact unit constraints on the remaining quotient carrier

The original (z,mathfrak a)=(v,mathfrak a)=(z,v)=1, together with the first and third quotient identities, implies gcd(k,z)=gcd(k,v)=1. Reducing the second modulo z gives v*l=-f*k mod z, with v,k units modulo z, hence gcd(abs(l),z)=gcd(abs(f),z), as an exact equality of gcds including prime powers. In particular the generic remaining carrier is not an unrestricted pair of quotient integers. These identities do not prove any cancellation, and should be retained if using a subsequent reciprocal representation. The source separation still prevents the fixed-power small-f shortcut noted in R198. No full F041 W4/G3/A10/A14/A19/A21 or original same-spectrum input closure.

## B01 Smooth determinant multipliers and exact second Fourier localization

Retain R199-R201 actual positive smooth long Cauchy square on a verified R176 rough grouped prefix. N=2^D0>4, k0=32768, actual fixed rank r0=27409..32768, squarefree cluster d,d'~Q, c N^.49<=Q<=N^.5978, literal bounded w(d), cluster P_N=(N^t1,N^u1) with t1>.5977/32768 and bounded fixed-order reciprocal symmetric sums. Actual a_x independent of d,h is on positive odd x>1, x<=C A, A<=C N^.22, C A<Q; actual b_y on O(B) integers, A,B>=1, AB<=C N, E_a<=C A,E_b<=C B. The uniform original primitive-to-centered conversion is counted once. Retain the same W_B(y)=psi(y/B), fixed nonnegative C-infinity compact support, >=1 on the true long interval. Original noncoprime/cross-nonunit physical sectors have their verified R199 payments; work on actual coprime d,d' and x,x' units modulo M=d*d'. Other masks independent of individual j may be retained.

Let U(theta) be a smooth periodic multiplier on the circle, allowed to vary with actual d,d',x,x' and fixed outer data, with uniform bounds ||U^(i)||_infty<=C_i B^i for each fixed derivative order used (include i=0). It multiplies the actual harmonic Gram component at theta=j/M. This is a smooth selection/weight in one exact linear partition of the harmonic square, not a claim that an arbitrary sharp interval mask has these derivative bounds. For example U=1, or a fixed-shape smooth cutoff in B*theta (periodized with support away from the endpoints when needed), or a smooth cutoff on scale N^eta/B with derivative bounds at most C_i B^i, are allowed. In the last example if the cutoff covers the circle take U=1. Define
 F(theta)=U(theta)*W_hat_B(theta), W_hat_B(theta)=sum_y W_B(y)e(theta*y).
For each fixed i and J, the same finite-difference proof as R199, applied to y^i W_B(y) and the product rule, gives
 |F^(i)(theta)|<=C_(i,J) B^(i+1)(1+B||theta||)^(-J).
Here (y/B)^i psi(y/B) is a fixed smooth compactly supported function, so every derivative order is bounded uniformly. Thus integral over one circle |F^(i)|<=C_i B^i. No external transform theorem or new input is used.

For a fixed actual pair, use the exact primitive inclusion-exclusion k=k1*k2,k1|d,k2|d', e=M/k, e1=d/k1,e2=d'/k2. Let r be centered NR modulo e, with the same actual R as R199/R200. If e=1 there is no nonzero centered j divisible by k. Otherwise r!=0 and e1|x*r-N,e2|x'*r-N. The signed j sum at this inclusion-exclusion term is exactly
 C_e(r)=sum_{n mod e} F(n/e)e(-n*r/e)-F(0),
since j=k*n, centered nonzero, and the periodic F allows any complete representatives. In particular the subtraction of the zero term is mandatory; dropping it would alter the original primitive sum.

If e>=B, the full n sum K_e(r) has trivial bound C e by the decay of F and spacing 1/e. For a fixed positive integer J, its Jth cyclic finite difference has absolute sum <=e^(1-J) integral_0^1 |F^(J)(theta)| dtheta<=C_J e^(1-J) B^J. To verify the first inequality, express each Jth difference as the repeated integral of F^(J) over J variables in [0,1/e]. For fixed last J-1 variables, summing the first integration interval over all n partitions one shifted circle, so the absolute sum is bounded by e^(-(J-1)) times the integral. Multiply the original Fourier sum by (1-e(r/e))^J and use |1-e(r/e)|>=c|r|/e for centered r. Combining with the trivial bound proves the second localization
 |K_e(r)|<=C_J e(1+|r|/B)^(-J), e>=B.
Consequently C_e(r)=K_e(r)-F(0) has a rapidly decaying CRT component plus the EXACT density term -F(0). If U(0)=0, then the latter vanishes identically. If U(0)!=0 it must be included with its original mu(k) sign. This proof is uniform in the genuine pair-dependent smooth multipliers; arbitrary BV or moving sharp cutoffs of R200 are not silently treated as smooth.

If 1<e<B, use the decay of F directly on NONZERO n mod e. For fixed J>=2,
 |C_e(r)|<=sum_{n mod e,n!=0}|F(n/e)|<=C_J B (e/B)^J,
by summing (B*|n|/e)^(-J) over signed n. This is uniform in r and in all allowed U. It is essential not to pay the two terms K_e(r),F(0) separately in this small-e range, where they may cancel exactly. e=1 contributes zero. This gives an exact partition of the original primitive sum by active scale e, not an arbitrary original conductor-pair deletion.

## B02 Fixed-rank cluster count removes the subpower loss and gives a log-free completion

For each fixed actual x,x',k1,k2 and nonzero centered r, both integers x*r-N and x'*r-N are nonzero because x,x' are odd >1 and N is a power of two. They have uniformly polynomial size (r<=C Q^2/(k1*k2)). Since all cluster primes exceed N^t1, the number of distinct cluster primes dividing either integer is bounded by a fixed constant independent of N. Hence the number of possible actual cluster divisors e1|x*r-N and e2|x'*r-N is bounded by C_r (indeed by 2 to a fixed power), not merely N^eps. The pair d=k1 e1,d'=k2 e2 is determined. This observation also improves R200's general BV near-interval fixed-pair bound to O_r(V0 B log(2N)) by harmonic summation in r instead of the selectable divisor subpower. The implicit constants depend on the fixed cluster bounds and fixed rank; no claim numerical uniformity as rank varies.

For e>=B, after the actual 1/M normalization the rapid component K_e(r) is bounded by C_J/k * (1+|r|/B)^(-J), with k=k1*k2. Sum over actual e1,e2 via the bounded fixed-r divisor count, then over r; for J>=2 the latter sum is O(B). Thus its total contribution for fixed k1,k2 is O_r(B/k). Moreover restricting to |r|>=B*N^eta gives O_(r,J)(B/k)*N^(-eta*(J-1)) by the same decreasing-tail integral. All these are absolute bounds AFTER the full signed n sum in the actual inclusion-exclusion term.

The density term for e>=B is exactly
 -F(0)*w(d)*conj(w(d'))/(d*d') * mu(k1*k2)
per actual conductor pair and inclusion-exclusion term. It is not assumed zero by the primitive mask or by arbitrary restrictions on e. At fixed k1,k2 the number of actual d,d' is <=C_r Q^2/k, since each conductor containing a prescribed cluster divisor k_i has bounded reciprocal extension mass <=C_r/k_i and size O(Q). With F(0)<=C B and M~Q^2 this gives absolute envelope O_r(B/k). This remains true for pair-dependent U(0) and physical pair masks. For e<B the direct nonzero-n bound of B01 and the same extension count give O_r(B/k); if e<=B*N^(-delta0) for fixed delta0>0, it improves by N^(-delta0*J). Finally sum over the actual k1,k2 using the bounded total reciprocal mass of all cluster divisors of fixed ranks <=r0. Therefore the entire fixed-(x,x') smooth determinant completion satisfies
 sum_actual coprime d,d', cross units |w(d)*w(d')|/M * |sum_{j centered unit} F(j/M)e(-N*j*R/M)|
 <= C_r B.
The constant depends on finitely many fixed derivative bounds of U and psi. This is a genuinely log-free estimate for smooth moving selections, whereas R200's interval method uses the geometric harmonic sum. On the full physical unweighted j sum R182 already supplies O_r(B) by its pointwise positive product argument; the novelty is the smooth moving selection and its exact second localization, not a new strict dense saving.

For one valid exact partition of a smooth Gram sector, first expand primitive inclusion-exclusion; separately pay small active e<=B*N^(-delta0) by the direct nonzero-n estimate; for e>=B pay the far CRT residue component K_e(r) with |r|>=B*N^eta to arbitrary fixed power precision. The surviving active e<B band (if retained) is still evaluated by C_e, not by dropping its subtraction. If U(0)=0, the density term is absent exactly, and only |r|<B*N^eta and the intermediate active e band survive. If U(0)!=0, the signed density term with the actual e>=B restriction remains. For a smooth partition including the central determinant band, U(0) may equal 1; it cannot be set to zero just to simplify the proof. Any previously paid physical whole-conductor mask is compatible, but arbitrary earlier sharp-j masks require R200/R201 or separate justification. This is a partition of one exact linear expansion of the same smooth square, and bounds are not multiplied across different decompositions.

## B03 Direct small FULL CRT residue sector (not merely a selected inclusion-exclusion term)

On R199's actual near determinant carrier |j|<M*N^eta/B, select the whole actual conductor pairs, for each fixed x,x', for which the FULL centered r_full=NR mod M satisfies 0<|r_full|<=R0. It is a unit mod M. Both d|x*r_full-N and d'|x'*r_full-N hold. By the same bounded fixed-cluster-prime argument there are O_r(R0) actual pairs (if R0<1 none). For each pair, the absolute primitive near-j sum with any |U(j)|<=V0 is <=C V0 M N^eta, since there are at most 2 M N^eta/B nonzero centered integers j and sup|W_hat_B|<=C B. After literal 1/M normalization the entire fixed-short-pair selection costs O_r(V0 N^eta R0). This is a bound on a whole original conductor-pair mask, not just a condition on r modulo a varying active sub-conductor. Choosing R0=B*N^(-eta-delta0) yields O_r(V0 B N^-delta0), with no subpower loss. Return through the actual a_x,a_x' and E_b by triangle to obtain O_r(V0 A E_a E_b B N^-delta0)<=C_r V0 N^(2-delta0). The selection is compatible with previously paid physical masks and arbitrary sub-selections of the near j window because its proof uses the absolute count of the true j. No assertion that typical actual pairs have such a small r_full. This local payment is distinct from B02's far ACTIVE-residue decay inside inclusion-exclusion; r_full and r must not be identified on arbitrary k.

## B04 Remaining signed target and limitation

On dense AB~N,E_a E_b~N, B02's full fixed-pair envelope returns only E_a E_b AB~N^2 by triangle, even with no subpower/logarithmic loss. The necessary additional all-log gain must come from the actual signed sum over x,x',d,d',k1,k2 of the localized K_e and its exact density subtraction (or a different source proof). The small-full-residue payment B03 does not cover |r_full| of order B or larger. The second smooth localization is not a proof of cancellation between conductor pairs or of the high active-rank factorial moment. The source all-log target cannot be satisfied by a fixed constant saving from rank size. Other mixed/smooth-radical/nonclustered consumers remain separate; final Abel transfer requires all remaining sectors. No new complete high rank or root closure.

## Status

A01–A02 extend R200's first-quotient divisor gate through its actual cancellation center, with the real n1 progression and whole h interval retained. A03 records exact remaining unit constraints. B01–B02 prove a log-free smooth moving determinant completion, an exact second CRT-residue localization, and the necessary signed zero-frequency density correction. B03 pays the small full-CRT-residue actual whole-conductor sector. Neither general dense F041 W2/W4/G3/A10/A14/A19/A21 nor F043 signed dense high-rank/nonclustered/P01/P13/P57/P62 is closed. Complete paid Full87 ranks remain 27408/32768. No new external theorem or axiom, Lean edits, compilation, independent kernel replay or formula acceptance. construction_ready=false.
