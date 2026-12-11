# R174 — two-coordinate inverse-spectrum completion and volume-adaptive amplitude payment

Baseline 58ec7a703ee4eeac43d1d6a49f0e296777a3e916 (R173), R172/R171/R170/R169/R164/R163/R150/R149/R142. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem, axiom, Lean edit or acceptance.

## A01 Exact two-coordinate Fourier transform of the actual inverse spectrum

Retain R173 primitive common-slot carrier ell=p*q distinct odd primes, b,b'~D, b!=b', gcd(bb',ell)=gcd(a0*e,bb'*ell)=1, actual fixed f,G,e,slots,xi. Keep R169 determinant and R170 corrected width. For local p, put B=b*b' mod p, c=a0*(b'-b)^2/B, C=e*q^2*B (unit); d_p(h) is R172's normalized Fourier transform of F_p(j)=chi_p(j(j+4a0)), with d_p(0)=-1/p. The dense term of R173 A01 is G(k,y)=sum_{h!=0} d_p(h)e_p(h*c-k*y/(C*h)). Define normalized two-coordinate Fourier coefficients with negative signs in both arguments:
 ghat(r,s)=p^-2 sum_{k,y mod p} G(k,y)e_p(-r*k-s*y).
For fixed h, sum over y by exact orthogonality: k=-s*C*h, giving the normalized transform p^-1 e_p(r*s*C*h) of the chirp e_p(-ky/(C*h)). Consequently
 ghat(r,s) = p^-1 [F_p(c+C*r*s)-d_p(0)].
This is an exact identity for ALL r,s, including zero. It uses the real R173 physical scaling C, not the pair-dependent abstract frequency indices before CRT. Thus |ghat(r,s)|<=2/p, even though the original h-spectrum is dense and has L2 norm comparable to 1. On the common physical unit stratum use G^*(k,y)=1_{k!=0,y!=0}G(k,y). Because G(0,y)=G(k,0)=G(0,0)=F_p(c)+1/p (constant), exact inclusion-exclusion of the two physical axes gives
 ghat^*(r,s)=ghat(r,s)-G(0,0)/p*(1_{s=0}+1_{r=0})+G(0,0)/p^2.
Hence |ghat^*|<=C0/p uniformly, with an absolute constant. The analogous local q calculation uses C=e*p^2*B mod q. By CRT the product of both nonconstant local terms on the physical common-unit stratum has normalized two-coordinate Fourier coefficients bounded by C0^2/ell. Denote it by G_ell^*(k,y). No other constant/axis correction of R172's full pair kernel is omitted; this is a selected exact component.

For any consecutive integer intervals I,J of lengths O(K),O(Y) and any real shifts alpha,omega, finite Fourier inversion and the elementary geometric estimate sum_{r mod ell}|sum_{k in I} e((alpha+r/ell)*k)|<=C(K+ell)log(2ell) give
 |sum_{k in I,y in J} G_ell^*(k,y) e(alpha*k+omega*y)|
 <= C (K+ell)(Y+ell) log^2(2ell)/ell.
The geometric bound follows by sorting distances to the nearest integer; at most O(1) grid points are in each distance bin of width 1/ell. It is uniform in actual real shifts and interval locations. This is a signed estimate for a complete common rectangle with its physical unit restriction already built into G^*. An arbitrary additional b-dependent k,y mask is NOT allowed here. Common interval restrictions are allowed; for other masks prove a separate transfer or retain original pre-cut obligations.

## A02 Two-coordinate central bands on the genuine b-only pair frequencies

Use the original bounded b coefficients lambda_b independent of k,y at fixed xi, actual real shifts theta_b=-X*xi/(b*ell), phi_b=Nf/(b*ell*C_source*xi), X=C_source/(G_source*e), Z=|Nf|/C_source. The b,b' CRT pair part has normalized Fourier lane coefficient of magnitude <=C/D, with actual frequencies
 alpha=theta_b-theta_b'+A/Q0, omega=phi_b-phi_b'+B0/Q0 mod 1,
 Q0=bb'/g, g=gcd(b,b'), u=b/g,v=b'/g,n0=uv.
The b-only A,B0 graph satisfies A*B0=c0 mod n0 unit and fiber <=g, as R149/R163 (unit CRT scalings included). Select any subset of these actual lanes for which both circular frequencies lie within W1,W2 of zero, respectively, with W_i<=1/4. Choose integer lifts around the unwrapped real centers of magnitudes <=C X*Delta/(g ell), <=C Z*Delta/(g ell) for |b-b'|<=Delta<=C D, using periodicity to select a lift (endpoints may use fixed constant factors). The widths are O(Q0 W1),O(Q0 W2). The integer product A*B0 is nonzero by the congruence and varies over an interval of length
 O(Q0^2 W1 W2 + (X Delta/(g ell))*Q0 W2 + (Z Delta/(g ell))*Q0 W1).
Count its possible values in the one residue class mod n0, then use elementary divisor subpower for each value, all lifts polynomially bounded. Including the genuine multiplicity <=g gives the actual selected lane count
 <= x^eps g [1+D^2 W1 W2+(Delta/ell)(X W2+Z W1)].
This argument retains both reciprocal real centers. It applies to every actual b,b' with the primitive hypotheses, without equal-slot-parameter or squarefree b restrictions. It is not a count of full b*ell Fourier lanes; the slot component has been factored exactly and is treated by A01.

Apply A01 to each selected b-only lane times the double-nonconstant slot product on the actual common rectangle, then triangle over those lanes and b,b'. The R150 gcd-weight count sum_{b!=b'}g<=x^eps D^2 yields the following normalized bound on the contribution to the ORIGINAL energy expansion, divided by D^2 K Y:
 <= x^eps (K+ell)(Y+ell)/(K Y D ell)
       * [1+D^2 W1 W2+(D/ell)(X W2+Z W1)].
Only b,b' distinct are included. It holds for a selection independent of the physical k,y, with bounded original separated b coefficients and full actual common pre-cut rectangle. It does not require coefficients independent of y after summing the lanes, because A01 was applied to every exact real-frequency lane individually. The proof does not multiply unrelated bounds: each lane's signed rectangle contribution is estimated once, and the actual lane count is applied to that same selected set.

## A03 Nominal budget and exact limitations

At W1,W2 of order 1/ell the bracket is [1+D^2/ell^2+(X+Z)D/ell^2]. Use nominal D_exp=.401955995, ell_exp=.392168010, K_exp=.196184005, Y_exp=.392124005. The padding exponent of (K+ell)(Y+ell)/(KY) is .196028010. Under the explicit real-shift condition X+Z<=C x^.59804, the bracket exponent is at most max(0,.019575970,.215659975)=.215659975. The normalized energy exponent is thus at most
 .196028010-.401955995-.392168010+.215659975=-.382436020.
Against the original local diagnostic demand -.382286005 this has a strict nominal reserve .000150015 before selectable eps. For long K=.216184005 the same bound improves by .02 if the stated phase gate holds. This is payment-quality for the DOUBLE-NONCONSTANT slot component and the joint CENTRAL b-only real frequency bands only. It is a new two-coordinate bound stronger on that selected set than R173's single y-band estimate (different selected sets, so do not claim an improvement on the entire R173 band). The small reserve must be checked against every original transport loss before actual W4 payment; no all-parameter phase census is asserted. Do not extrapolate this to arbitrary translated frequency cells: their integer product variation includes the translated centers, and the near-zero bound cannot be reused without those terms. The dense noncentral bands, other exact slot components, mask transport, other original scales/nonprimitive strata and W4/G3/A10/A14/A19/A21 remain open.

## B01 Full-product second moment on the exact rough multilinear rectangles

Retain R173 B01-B02 actual Full87 rough long-II multilinear sector, primitive rank/shell Q<=d<2Q with N^.49/2<=Q<=N^.5978, literal bounded w(d)=d*lambda_d, N=2^D0>4, original ordered labels, cutoffs, four smooth walls, and normalized log coefficients. Reuse exactly R173 B01's positive threshold mixture and monotone grid partition into retained product rectangles, with excluded boundary all-log paid. In this rough sector all prime variables exceed H, their number J0 is fixed in terms of epsilon0, and repeated large primes have been paid by R172; restoring repeated tuples in the rectangular sum has the same previously bounded error. Do not extend the rectangularization to nontrivial smooth parts without proving their coefficient and support transport.

For one retained rectangle let l_i be its integer lengths, L_i the parent dyadic scales, V=prod_i l_i and P=prod_i L_i<=C N. Write
 S(chi)=prod_i S_i(chi), S_i(chi)=sum_{s in I_i prime} a_i(s)chi(s), |a_i(s)|<=1.
As R173, the product has coefficient L1<=V and pointwise coefficient <=J0! by actual labelled prime factorization, hence coefficient squared L2 energy <=J0! V. The support lies in [1,C_J0 P] (not an interval of length V; do not substitute V for the support length). The registered primitive large sieve therefore gives
 sum_{d~Q} d/phi(d) sum_{chi primitive} |S(chi)|^2
 <= C log^C N (P+Q^2) V.
This is the actual joint product second moment on the same rectangle, with all prime-variable constraints encoded in independent coefficients and the retained cell. The weighted total number of primitive modes in this whole-conductor shell is <=sum_{d~Q} d<=C Q^2 (primitive count <=phi(d)); no density assumption. The primitive discrepancy on the rectangle is the exact sum with weights w(d)/phi(d), phase conj(chi(N)), and S(chi).

## B02 Two-sided amplitude payment at volume-adaptive thresholds

Fix delta>0. Define the high threshold T_hi=N^delta*(P+Q^2)/Q, and low threshold T_lo=N^-delta*V/Q. On the actual mode set |S|>=T_hi, use |S|<=|S|^2/T_hi and the SAME joint moment of B01, inserting the original bounded w(d), converting d/phi(d) to 1/phi(d) by d>=Q and keeping the actual target phase (absolute value one). The total contribution in absolute value is
 <= C log^C N (P+Q^2)V/(Q*T_hi)
 = C log^C N V N^-delta.
On |S|<=T_lo the total absolute contribution is <=C Q*T_lo=C V N^-delta by the actual mode count. These two selections are disjoint for large N since V<=C P and delta>0 (or use a positive union bound), and all estimates are proportional to the ACTUAL cell volume V. Summing disjoint cell volumes <=C P, integrating the positive mixture of mass one, and summing polylog boxes/shells and fixed many factor counts pays both sides to O_A(N/log^A N). The threshold may depend on the rectangle and actual conductor shell, not on a freely variable target; the selection is on the exact rectangularized expansion. No assumption of pointwise character cancellation or cancellation of coefficients is used.

For the highest shells Q~N^.5978 and P~N, the upper threshold exponent is .5978+delta and the lower threshold exponent is log_N V-.5978-delta. For a small grid exponent delta_grid and J0 prime variables, V~N^(1-J0*delta_grid) on these boxes, so the lower exponent is .4022-J0*delta_grid-delta. This high-amplitude payment requires only the FULL PRODUCT to exceed about N^.5978, not any one group to be near full amplitude as in R173. Example four balanced factors with |S_i|~N^.18 have product ~N^.72 and are paid on Q~N^.5978 without demanding any near-maximal factor. This is a numerical illustration of the criterion, not an assertion such character modes exist. Very small products are also paid without any high-moment exceptional count.

## B03 General joint amplitude profiles using the registered grouped moments

For an actual rectangle as B01, fix dyadic amplitude bins for every factor (nonzero |S_i| in (A_i,2A_i], zero products contribute zero). Values below N^-C for a sufficiently large fixed C can be charged by the total-mode count and trivial bounds on other factors; equivalently use B02 to remove them whenever the whole product is below T_lo, since every other |S_i|<=C N. Thus on the surviving set only O(log N) bins per fixed factor are needed. For each nonempty subset G and fixed positive integer t, let P_G=prod L_i,V_G=prod l_i,A_G=prod A_i over G. R173 B02's grouped moment yields a weighted count upper bound C log^C N (P_G^t+Q^2)V_G^t/A_G^(2t). The simultaneous profile set is a subset of each such group's selection, so take the minimum with the trivial Q^2 count, without assuming independence:
 |E_profile| <= C log^C N (prod_i A_i)/Q
 * min[ Q^2, min_{G,t} ((P_G^t+Q^2)V_G^t/A_G^(2t)) ].
Take any FIXED finite collection of t values, not an unbounded optimization with uncontrolled constants. Every profile for which the right-hand side without logs is <=V N^-delta (fixed reserve) is all-log paid by the same volume summation. This is a genuine combined high/low/mixed amplitude criterion on the actual mode set. It does not combine separate moments multiplicatively. It contains B02 up to constants and can additionally pay profiles with one unusually large grouped product even when the full product is intermediate, provided the displayed inequality holds. No universal claim of improved exponent for every profile is made.

## B04 Remaining intermediate dense modes

On near-balanced boxes with P~N, small grid exponent and all individual prime sums at approximately square-root scale, their full product has size about sqrt(V). For Q~N^.5978, this lies strictly between the two B02 thresholds for small fixed delta. Even on an exact four-prime rectangle with scales L_i~N^.25, taking amplitudes ~sqrt(l_i), the grouped count bound for any G,t is comparable to at least Q^2 up to constants, because V_G^t/A_G^(2t)~1 and P_G^t+Q^2>=Q^2. Thus these upper bounds alone do not enforce any count reduction for the intermediate profile. The ordinary moment envelope Q sqrt(V) remains too large on high shells (without grid padding, exponent 1.0978); there is no lower bound inferred for the true signed discrepancy. A proof must use the actual target phase conj(chi(N)) and correlations across these dense modes, or another registered provider with its hypotheses proved. The high/low amplitude payment does not resolve the remaining c x w mixed terms, smooth-radical long sectors, nonclustered complement or other F043 consumers. Full actual paid rank count remains 27408/32768.

## Status

A01-A03 give exact flat two-coordinate Fourier coefficients of the double-nonconstant inverse spectrum on the physical unit region and a payment-quality local bound for the joint central real frequency bands under explicit phase conditions. Dense noncentral and full W4 closure remain open. B01-B03 pay high and low full-product modes on the exact rough multilinear rectangles and provide a joint amplitude profile criterion. The typical dense intermediate signed modes remain open. No full F041 W4/G3/A10/A14/A19/A21 or F043 high-rank/nonclustered/P01/P13/P57/P62 closure. No external theorem/axiom, Lean edits, compilation, independent kernel replay or accepted formula. construction_ready=false.
