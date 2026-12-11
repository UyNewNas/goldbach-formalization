# R203 — complete second-quotient divisor gate and active CRT residue progression payment

Baseline b9bcc2ccaf841c6a22cf63ad76de5ff718493f58 (R202); branch comparison identical. DESIGN ONLY. Preserve frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs. No new external theorem/axiom, Lean edit or acceptance. The new gates below do not resolve either general dense complement.

## A01 Actual fixed-second-quotient count and its geometric weight

Retain R192–R202 actual original W2 at fixed d, xi, class and endpoints, q=q_f=(n1-n2)/(d*f) integral in [q0,q1], q0~Q, signed nonzero f~F, n_i~U,r_i~R,s_i~S,n1!=n2. Write Z=RS,z=r1*s1,v=r2*s2,c=n1*v,C=UZ,G=gcd(abs(mathfrak a*f),c),m=c/G>1. The actual centered inverse integer t is a nonzero unit mod m. All original coefficients, unit conditions, actual product restrictions and whole fixed signed h interval are retained. H<=x^eps H0 with H0=Q Z^2/V,x=UV and H<=S on the indicated original geometry. The original W2 outside coefficient is <=C_const/(Q Z^2). The true nonzero quotient integers k,l satisfy R199:
 G*d*q*z*t+mathfrak a=n1*k,
 G*z*t-f*k=v*l,
 n2*k-mathfrak a=d*q*v*l.
The m=1,P=0,P'=0 cases were separately paid and are excluded here. No converse extension of this carrier is made.

At fixed actual (q,f,G,l,v), the last identity implies n2 divides the nonzero integer mathfrak a+d*q*v*l, since n2*k!=0. By the ordinary divisor bound there are x^eps actual n2, hence k and n1 are determined. The second identity fixes the nonzero integer z*t=(f*k+v*l)/G. Count its signed factorizations, and the genuine ordered factorizations of z,v, by x^eps. All quantities are polynomially bounded on the original scales. There are O(Z) possible v, so the number of genuine tuples at fixed (q,f,G,l) is <=x^eps Z. This uses true q,f and not a uniform distribution of the original alpha coefficients.

Combining the last two quotient identities gives the exact relation
 G*n2*z*t=n1*v*l+mathfrak a*f=c*l+mathfrak a*f.
The right side is nonzero because t!=0. Therefore the actual full signed h interval satisfies
 |K_h(t/m)| <= C min(H,c*n2*z/|c*l+mathfrak a*f|).
When |l|>=C0*abs(mathfrak a*f)/(U Z), with fixed C0 large enough relative to the dyadic lower bound c>=c_const U Z, the denominator is >=c_const U Z |l|. The numerator is O(U^2 Z^2), giving
 |K_h(t/m)| <= C U Z/|l|.
For the complementary cancellation-center range retain the exact bound H, not the distant bound.

## A02 Entire second-quotient gcd gate, including the center

Fix any positive polynomial-size integer M2 allowed to depend on actual (q,f,G) and fixed outer data but independent of individual l,n1,n2,z,v,t,k,h. Select the entire actual sector gcd(abs(l),M2)>=T, T>=1. As before the harmonic sum of nonzero signed l in this selection is <=x^eps/T, by union over divisors L|M2,L>=T and the sum of reciprocals of nonzero multiples of L. The number of selected l in any centered range 0<|l|<=L0 is <=x^eps L0/T, without an additive unit term. Both statements are uniform in the allowed q,f,G dependence of M2.

On the distant region in A01 multiply the per-l count x^eps Z and the true geometric bound U Z/|l|. Sum l harmonically in the selected divisor class, G|abs(mathfrak a*f) at divisor cost, O(Q) actual q and O(F) actual f. Insert the literal 1/(Q Z^2) outside factor. This gives
 |W2_distant,l-gcd|<=x^eps F U/T<=x^eps U^2/(d Q T),
using F<=C U/(dQ) on the true carrier. On the near region use L0=C0*abs(mathfrak a*f)/(U Z), bounded on the entire actual f block by C abs(mathfrak a)/(d Q Z) (here and below abs(mathfrak a) denotes its ordinary absolute value). The integer count above with the per-l tuple bound and |K_h|<=C H yields
 |W2_near,l-gcd|<=x^eps F H L0/(Z T).
Relative to U^2/(dQ), this is at most x^eps H L0/(U Z T)<=x^eps abs(mathfrak a)/(d x T), using H0 and x=UV. Thus on the entire selected region
 |W2_{gcd(abs(l),M2)>=T}|<=x^eps U^2/(dQ T) * [1+abs(mathfrak a)/(d x)].
On the frozen source abs(mathfrak a)/x<=x^kappa and d>=1, so the bracket is O(x^kappa). Choose the sufficient threshold T=x^(sigma+6kappa), or slightly larger with reserve. The resulting bound has the required direct W2 saving sigma+5kappa before selectable losses. Restore the original Wbare logarithm, single original phase cost x^(5kappa+o(1)) and source selectable/normalization allowance x^(sigma/10), with strict reserve over E2-final's sigma/2. This pays the whole indicated l divisor region, including the center c*l near -mathfrak a*f. Unlike R202's first-quotient argument, the simple near-l count costs up to an extra kappa, explicitly retained here; do not claim the smaller threshold sigma+5kappa suffices without another estimate. If M2 has no eligible divisor or the actual near interval is empty there is nothing to pay.

This extends R200's small-l and R202's first-k divisor gates to the full second-quotient divisor sector with independent fixed M2. It permits further h-independent tuple restrictions, so exact complements of prior direct W2 selections may be used. It is not a proof of general large-l cancellation, and no sparse-support or average-over-free-target premise has been added. The original gcd(k,z)=gcd(k,v)=1 and gcd(l,z)=gcd(f,z) of R202 remain genuine constraints. The generic coprime double-quotient carrier may evade every one of these fixed divisor gates; no complete W2, W4/G3/A10/A14/A19/A21 or same-spectrum binding.

## B01 Exact full-density cancellation and why it must be retained on active sub-selections

Retain R199–R202 true positive smooth long Cauchy square on verified R176 rough grouped prefixes: N=2^D0>4,k0=32768,fixed rank r0=27409..32768, actual squarefree cluster d,d'~Q,c N^.49<=Q<=N^.5978, literal bounded w(d)=d*lambda_d, actual cluster primes >N^t1, t1>.5977/32768 and bounded fixed-order reciprocal symmetric sums. Actual d-independent a_x supported on positive odd x>1,x<=C A,A<=C N^.22,C A<Q; actual long b_y on O(B) integers,A,B>=1,AB<=C N,E_a<=C A,E_b<=C B. Original primitive-to-centered conversion paid once. Use W_B(y)=psi(y/B) nonnegative fixed smooth compact support >=1 on the original long interval. Noncoprime conductor and cross-nonunit sectors have R199's verified payments; retain coprime d,d' with x,x' units mod M=d*d'. All estimates below are additive components of the same actual smooth Cauchy square.

Let U(theta) be any R202 admissible smooth periodic multiplier with uniform fixed-order derivative bounds O_i(B^i), allowed to depend on actual d,d',x,x' but NOT on the inclusion-exclusion divisor k. Let F(theta)=U(theta)*W_hat_B(theta), W_hat_B(theta)=sum_y W_B(y)e(theta*y). The actual primitive j sum has the exact expansion
 J_M = sum_{j mod M,(j,M)=1} F(j/M)e(-N*j*R/M)
     = sum_{k|M} mu(k) C_e(r),
 where e=M/k, R=inv(x) mod d and inv(x') mod d', r=centered N*R mod e,
 C_e(r)=K_e(r)-F(0),
 K_e(r)=sum_{n mod e} F(n/e)e(-n*r/e).
For e=1 use r=0,K_1(0)=F(0),C_1(0)=0, exactly. All terms use the same pair-dependent F, independent of k. Since M>1, sum_{k|M}mu(k)=0. Hence the TOTAL primitive sum equals sum_{k|M}mu(k) K_e(r), including e=1. This elementary exact cancellation of the all-divisor zero-mode subtraction does NOT imply that the subtraction disappears after choosing any proper set of active e or r.

For example take a fixed threshold B, use R202's direct nonzero-n bound for e<B, and its localized K_e(r) for e>=B. The exact decomposition is
 J_M = sum_{k:e<B} mu(k) C_e(r)
       +sum_{k:e>=B} mu(k) K_e(r)
       -F(0)*sum_{k:e>=B} mu(k).
The last term is the density correction. Equivalently its coefficient is +sum_{k:e<B}mu(k). In particular dropping this density term after paying small e is invalid: in that sector K_e is close to F(0), not close to zero. If a threshold happens to coincide exactly with a rank cut on the genuine M, the signed sum of mu reduces to the elementary alternating binomial tail, as already observed in R185; no assertion of such rank separation uniformly on the actual B boxes. This exact identity is a bookkeeping clarification, not a new saving or a proof that the density and remaining high active local kernel cancel in their arithmetic average.

## B02 New full active CRT progression estimate including BOTH localized kernel and density

Fix x,x' and each k1,k2 (k=k1*k2,k1|d,k2|d',e1=d/k1,e2=d'/k2,e=e1*e2). On e>1 the actual centered r is nonzero, a unit mod e, and
 e1 | x*r-N, e2 | x'*r-N.
Both integers are nonzero since x,x'>1 odd,N a power of two. Each has a bounded number of distinct cluster prime factors on the actual polynomial scales, so at most C_r pairs e1,e2 for every fixed x,x',k1,k2,r. Thus d,d' are determined up to C_r choices per r, with |r|<=C Q^2/k. This fixed-r count remains valid when restricting to an arbitrary actual physical pair mask independent of j. The literal normalization 1/M<=C/Q^2 and weights w remain. All active selections in this section are inside the inclusion-exclusion expansion, independent of individual j; they are NOT arbitrary selections of original primitive harmonics. Retain mu(k) in the exact expansion and bound the selected signed sector by absolute values only after its C_e completion.

Choose an integer L>=1 and any union of J0 residue classes modulo L, possibly depending on fixed x,x',k1,k2 and outer scales but NOT on actual d,d' once k1,k2 are fixed. The following bound holds for any further restriction to these selected actual r:
 sum_{actual d,d' at fixed k1,k2, selected r} |w(d)w(d')|/M * |C_e(r)|
 <= C_r J0/k * (1+B/L).
For e>=B, use R202's bound |K_e(r)|<=C_J e(1+|r|/B)^(-J) with fixed J>=2. With actual e<=C Q^2/k, its normalized contribution is <=C_J/k times the decaying weight. For one residue class, its sum over nonzero signed r is <=C_J(1+B/L), by sorting the two signs and integrating the decreasing envelope. The density term |F(0)|<=C B costs <=C B/Q^2 per pair; the number of selected r up to C Q^2/k is <=C J0(1+Q^2/(k L)). Since e>=B forces k<=C Q^2/B, the extra first-point term B/Q^2 is <=C/k. Hence the density obeys the same envelope C J0/k*(1+B/L). This explicitly pays the density on the identical selected active r set, rather than discarding it.

For e<B, retain C_e directly, not K_e and F(0) separately. R202 gives |C_e(r)|<=C_J B(e/B)^J<=C_J e for fixed J>=2. For fixed k all actual e are comparable to Q^2/k; more precisely e=M/k with Q^2<=M<=4Q^2, so when e<B the fixed scale E=Q^2/k is <=B. Then |r|<=C E, and the normalized bound per pair is <=C/k (or the sharper C B/Q^2*(E/B)^J). Counting the selected r with the same bounded conductor multiplicity gives <=C J0/k*(1+E/L)<=C J0/k*(1+B/L). This works across a shell that straddles B by using the disjoint e>=B,e<B portions. The e=1 case has C_1=0. No extra lower bound on e or B is needed.

If the selected class is the zero class L|r, the first-point terms can ALL be eliminated. For e>=B the sum of (1+|r|/B)^(-J) over nonzero multiples of L is <=C_J B/L, by integral comparison starting at zero. For its density term the number of nonzero multiples up to C Q^2/k is <=C Q^2/(k L), without +1. For e<B the same nonzero count and |C_e|<=C e give <=C E/(k L)<=C B/(k L). Thus the entire zero-class gate, including its density term, is
 sum_{actual d,d' at fixed k1,k2,L|r} |w(d)w(d')|/M*|C_e(r)| <= C_r B/(k L).
The latter remains uniform for an L depending on x,x',k1,k2 as allowed above. This is stronger than applying a generic BV interval bound to the active CRT residue and does not require a large B prefix. It uses the real nonzero residue, not an unrestricted residue class with a spurious additive unit count.

## B03 Large active-residue gcd and arbitrary small residue-class unions; exact square return

For each fixed x,x',k1,k2 choose a positive polynomial-size integer P1, independent of the varying actual d,d',j and r once these fixed data are given. Select the full active expansion terms for which gcd(abs(r),P1)>=T. By union over L|P1,L>=T and the zero-class estimate B02, the total at fixed k is <=N^eps B/(k T). If P1 is a product of at most a fixed number of distinct primes, with bounded exponents or squarefree, the divisor bound is a fixed constant, so the factor N^eps may be omitted. In particular P1=k1*k2 is allowed and has at most 2r0 distinct cluster primes, so this gives O_r(B/(k T)) with NO subpower loss for the actual common factor of the active CRT residue and the inactive prime product. One can also take P1=x*x' (ordinary divisor cost) or any specified nonzero polynomial-size expression in the fixed short pair. No selection that chooses P1 using the varying r or active conductors is licensed. The zero-class bound applies to the original C_e including its exact subtraction; it is not just a payment of K_e with an unpaid density component.

Sum over all k1,k2 via the bounded total reciprocal mass of fixed-rank cluster divisors. All selected expansion terms at fixed x,x' therefore cost <=N^eps B/T (O_r(B/T) for the fixed-prime-count case). Return to the actual short coefficients with (sum|a_x|)^2<=C A E_a, and the actual E_b multiplying the one smooth Cauchy square:
 |E_b * selected active-gcd sector| <= N^eps E_a E_b A B/T.
On AB<=C N,E_a E_b<=C N,T=N^delta0, this is N^(2-delta0+eps), a strict fixed-power payment. This includes the entire selected active-density component and is valid for all true short-prefix scales. It is an additive SECTOR OF THE EXACT INCLUSION-EXCLUSION EXPANSION of the smooth square, not a whole original conductor-pair mask. In particular the selection gcd(r,k)>=T refers to r modulo e=M/k, not r_full modulo M; do not claim it pays all original conductor pairs with that property for one chosen k. The complement includes other k terms for the same pair. This distinction is necessary for exact accounting.

For arbitrary allowed J0 residue classes modulo L, B02 similarly yields
 |E_b * selected active progression sector| <= C_r E_a E_b A J0(1+B/L)
after the same reciprocal sum, when the J0,L gate is uniform at each x,x',k1,k2. A sufficient gate for fixed-power saving is J0/B+J0/L<=C N^-delta0 (or use literal actual product and energies for sharper conditions). Unlike the zero class, this general gate has a necessary first-point allowance for very small residues in a translated class. This is a local estimate for entire specified progression selections, not a statement that the dense active r support occupies only such a union. It is compatible with the actual R202 smooth partition (or U=1) and prior physical masks independent of j; no arbitrary high-variation j mask has been transferred to this completion.

The remaining original signed near-residue and density sums, with generic coprime active residues and full dense short pair coefficient carrier, still have only the O_r(N^2) upper envelope. Neither the total cancellation of all-divisor zero subtractions in B01 nor the local progression savings in B02-B03 proves the required cancellation of the actual localized high active hit counts against the remaining density coefficient. No claim of all-log improvement for the full dense complement. R176 Abel transfer of the final estimate requires all additive sectors to be paid; mixed/smooth-radical and nonclustered consumers remain separate.

## Status

A01-A02 give a complete second-quotient divisor gate including the actual cancellation center, with the additional kappa cost explicitly paid. B01 records the exact all-divisor cancellation and the surviving density term after active-scale partition. B02-B03 give actual active CRT progression payments including BOTH the localized kernel and its density correction, and a full large-residue-gcd sector in the exact inclusion-exclusion expansion. Neither general dense F041 W2/W4/G3/A10/A14/A19/A21 nor F043 high-rank/nonclustered/P01/P13/P57/P62 is closed. Complete paid Full87 ranks remain 27408/32768. No new external theorem or axiom, Lean edits, compilation, independent kernel replay or formula acceptance. construction_ready=false.
