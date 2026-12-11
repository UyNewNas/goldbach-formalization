# R194 — retained W2 rational frequency arcs and long-polynomial separated sampling

Baseline cf7ea6524cb03ad21a52f18638c07d5e7b0ede18 (R193); branch compare identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. Re-read frozen analytic appendix at a988cba584d803ae2856a0de50efb582f4f3dd6a, ana:bare-domain, ana:f-phase, ana:W2-definition and original phase return. No new external theorem or axiom, Lean edit or acceptance.

## A01 Real rational-centered inverse-frequency count on the true original W2

Retain R192/R193 original W2 at fixed d, xi, class and endpoints, actual q_f=(n1-n2)/(df) integral in [q0,q1] with q0~Q, nonzero f,n1-n2, actual b=n2*r1,c=n1*r2*s2, n_i~U,r_i~R,s_i~S, all original units. The bounded original s coefficient is lambda'_s; the actual h coefficient is a fixed signed contiguous interval indicator (or a union of two), independent of the arithmetic variables. The outside coefficient is <=C/(Q R^2 S^2). Let G=gcd(abs(mathfrak a*f),c), m=c/G>1, a0=mathfrak a*f/G. The actual inverse frequency is t_s/m mod one, with t_s a unit residue satisfying s*t_s=a0*inv(b) mod m. All selections below are partitions of this exact inner s sum, keeping the whole original h interval; they are NOT assumed to be arbitrary new h weights to which a previous signed estimate applies.

Choose a rational center j/k with integers k>=1, 0<=j<k, and k<m, and a circular radius W_k<=1/(4k). For each actual s such that ||t_s/m-j/k||<=W_k, choose an integer lift t_s of its own residue with |k*t_s-j*m|<=k*m*W_k (fix ties). Such a lift is polynomially bounded. Set v_s=k*t_s-j*m. Then
 s*v_s=k*a0*inv(b) mod m.
The RHS is NONZERO modulo m because a0,b are units and 1<=k<m, so s*v_s is a nonzero integer. We do NOT need gcd(k,m)=1. Its absolute value is <=C S*k*m*W_k. Thus there are O(1+S*k*W_k) possible signed integer products in this one residue class, and each has at most x^eps actual factorizations into s and v_s by the elementary divisor bound. This proves
 #selected s <= x^eps(1+S*k*W_k)
uniformly in the true fixed b,c,f and real circle endpoints. It is a rational-center extension of the earlier centered inverse count; arbitrary translated centers without bounded rational denominators are not covered by this multiplication argument.

## A02 Return of all specified rational arcs directly to the original W2 budget

Write K_h(t)=sum_{h in the original fixed signed interval} e(h*t). The exact geometric bound is C min(H,1/||t||). On a nonzero rational arc j/k, 1<=j<k, W_k<=1/(4k), it is <=C k/min(j,k-j). This is uniform in the actual interval endpoints and does not replace the original coefficients. Apply A01 per center and sum over all j=1..k-1, using sum_j 1/min(j,k-j)<=C log(2k). Include all denominators 2<=k<=L with L<m on the considered outer tuples. Overlapping arcs can be assigned in a fixed deterministic order; the positive triangle bound remains valid for any subset of their union. The resulting selected whole-h inner sum satisfies
 |L_rational| <= x^eps [L^2 + S sum_{k<=L} k^2 W_k].
For the central arc j=0,k=1 separately with radius W_0<=1/4, the same product count and |K_h|<=C H give
 |L_central| <= x^eps H(1+S W_0).
No cancellation between different s is claimed; this pays selected rational regions of the actual signed sum by a legitimate absolute estimate after summing h.

R192/R193's true nonzero congruence count is <=x^eps U^2 R^2 S/d outer tuples, even on the additional mask m>L. Indeed for fixed n1,f, nonzero n2-n1 divisible by d*f costs <=C U/(d|f|) possibilities and sum f is harmonic; the original q_f range and all masks only decrease this positive count. Insert the genuine W2 normalization to obtain the direct complete-h-frequency estimate
 |W2_rational| <= x^eps U^2/(d Q) [L^2/S + sum_{k<=L} k^2 W_k],
and for the central arc
 |W2_central| <= x^eps U^2/(d Q) [H/S+H W_0].
These estimates are on the exact original W2, not the later b-only pair Fourier lanes or determinant bands. They may be used on R193's remaining small-G sector, with m>L enforced there; the large-G and m=1 payments remain disjoint. If m<=L, the A01 nonzero-residue argument for all k is not licensed; restrict to m>L or apply the prior small-reduced-modulus gate separately. There is no assertion that the same physical mask can be applied for free to a W4 signed completion.

Let delta=sigma+5kappa (or choose a slightly larger fixed delta with strict reserve). Choose L>=2 with L^2<=S*x^(-delta) and W_k<=c*x^(-delta)/(k*L^2) for 2<=k<=L, with c fixed small. Then the bracket is O(x^-delta). For the central arc take W_0<=c*x^-delta/H on nonempty h supports. The frozen source H/S<=x^eps (Q/U)D0<=x^(-8sigma+eps) since Q/U<1 on the medium geometry; therefore its bracket is also O(x^-delta) up to selectable losses, since kappa<=sigma/100. One can use floor L and cap radii to meet literal endpoint conditions. Alternatively W_k=c/(k H) gives bracket O(L^2/S+L^2/H) and pays when L^2<=min(S,H)*x^-delta. On the nominal R192/R193 scales H and S near exponent .196, one may take for example L=x^.09 under that latter gate if the actual scales satisfy it. This is a conditional local example, not a full parameter census. R192 original phase cost x^(5kappa+o(1)) ONCE and original selectable/normalizing allowance x^(sigma/10) return a saving exceeding sigma/2 on these selected regions. The thresholds are internal design choices; no change to any original formula.

## A03 Exact q relation and remaining direct W2 barrier

On the actual original carrier gcd(n1,n2)=1 and n1-n2=d*f*q_f imply n1 is coprime to d*f*q_f. On the subcarrier gcd(n1,G)=1, multiply the actual t_s inverse identity by G and reduce modulo n1:
 G*t_s*d*q_f*r1*s = -mathfrak a mod n1.
This follows from n2=-d*f*q_f mod n1 and cancellation of the unit f. It is an exact way to retain q_f in the residual inverse geometry; if n1 is not coprime to G, the reduction from the modulus m to n1 needs a separate treatment (the stated identity on the indicated subcarrier is valid since n1|m). In the small-G sector the q_f coefficient alpha_{n2}, with n2=n1-d*f*q_f, is still the ACTUAL coefficient. It need not be uniform on the q interval. Furthermore the companion modulus r2*s2 and all original coprimalities remain. Thus neither this congruence nor completing a single local q period proves the required signed direct W2 bound. The rational arcs of A02 do not cover the full circle at their paid widths. The remaining actual small-G complement still needs the strict x^(-sigma-5kappa) saving at source W2 scale. No full W4, G3, A10/A14/A19/A21 or original same-spectrum binding closure. This is an alternative direct source estimate and not a replacement for ClassicalInputs.

## B01 Sharper deterministic covering of ALL large values of the actual long polynomial

Retain R193 actual Full87 centered additive surrogate, true squarefree shell d~Q, N=2^D0>4, fixed k0=32768,r=27409..32768, actual bounded literal w(d), verified odd short group with x<=A, a_x independent of d,h, actual long b_y supported in an integer interval of O(B) points, E_a<=C A,E_b<=C B, AB<=C N, C A<Q, c N^.49<=Q<=N^.5978. The R189/R190 uniform primitive-to-centered conversion is paid once; no R192 bad-conductor deletion. All selections below use actual B_long(t)=sum_y b_y e(t*y) and actual primitive reduced fractions h/d. Translate the support in y by an integer to [0,C B] if desired, changing only the phase of B_long and not its modulus. Work with B>=1 (empty interval trivial). No positivity or assumed sparsity of b_y is required.

Partition the circle into M0=ceil(C0 B) equal half-open bins, where C0 is a fixed constant >=4 and may absorb the support constant. For M>0 select exactly the bins containing some point with |B_long(t)|>=M. In each selected bin choose one point t_j with this property. The full set of such bins covers the large-value set by definition; endpoint conventions cause no issue. We now bound their number J by a separated-sampling estimate, instead of R193's global derivative argument. Color the bin indices so that no two indices in one color are adjacent cyclically; three colors suffice for an odd or even cycle (the bounded trivial small cycles can be handled with singleton colors). Within a color the chosen t_j are circularly separated by at least 1/M0. In each color the matrix of evaluation of the actual long polynomial at these points has squared operator norm <=C B log(2B) by elementary finite Gram and Schur: diagonal geometric sum <=C B, offdiagonal <=C/||t_i-t_j||, and sorting distances at separation 1/M0 gives row sum O(M0 log(2M0)). This is the same elementary frequency spacing mechanism already used in R187-R193, now applied to actual chosen maxima and no additional external theorem. Hence
 J M^2 <= C B log(2B) E_b.
If M0 is bounded, the same bound follows directly by Cauchy and fixed-size counting. Therefore the total normalized arc length w and number J satisfy
 J <= C B log(2B) E_b/M^2,  w=J/M0 <= C log(2B) E_b/M^2.
The union consists of these original bins, so at most J arcs even without merging. R193's derivative cover had count O(E_b B^2/M^3), whereas this count replaces the factor B/M by a logarithm. This is a genuine bound for the actual full large-value set, not a choice of a sparse subset. If M exceeds all values it is empty.

## B02 Return with actual short/long energies rather than N-envelope too early

Apply R193 B02 moving multi-arc estimate on the exact harmonic selection |B_long(h/d)|>=M. Its square bounds can be enlarged to the covering union of B01, without changing the original selected discrepancy. The resulting true error satisfies
 |E_large| <= N^eps sqrt(E_a E_b) sqrt(w+J(1+A)/Q) sqrt(B+Q^2)
 <= N^eps (sqrt(E_a)*E_b/M) sqrt(1+(1+A) B/Q) sqrt(B+Q^2).
Absorb the logarithm into selectable eps. Put M=B*N^(-delta_L) for a fixed positive internal exponent delta_L. Then E_b<=C B and E_a<=C A, A>=1 on the nonempty actual short interval give
 |E_large| <= N^(eps+delta_L) sqrt(A) sqrt(1+AB/Q) sqrt(B+Q^2).
In particular retain the actual product AB<=C N, and expand the two square roots (sqrt(u+v)<=sqrt u+sqrt v) to see four explicit terms:
 N^(eps+delta_L) [sqrt(AB) + Q sqrt(A) + (AB)/sqrt(Q) + sqrt(A*AB*Q)].
This uses actual energies from the same verified grouped box, not a product of unrelated estimates. At A<=C N^.22, c N^.49<=Q<=N^.5978 and AB<=C N, the exponents before delta_L and eps are at most
 .5, .7078, .755, .9089,
respectively. Thus choose delta_L=.09, yielding maximum .9989 and strict reserve .0011. We have paid the ENTIRE actual large-amplitude harmonic region
 |B_long(h/d)| >= B*N^(-.09)
on this full indicated short group scale, with no extra B>=N^.30 condition. For a very short long interval the actual product and energy bounds remain valid and the selection may even be empty or full; the estimate is still the displayed sufficient bound. This strengthens R193's B*N^(-.05) gate and its extra lower bound for B. It is a different covering of the same harmonic region, not a new independent saving to add to R193. In general at A<=N^alpha,Q<=N^zeta,Q>=c N^zeta_min, the sufficient delta_L must be smaller than the minimum reserve from the four terms: 1/2, 1-zeta-alpha/2, zeta_min/2, (1-alpha-zeta)/2. Actual smaller E_b or AB may improve this gate. All statements preserve the actual coefficient arrays and fixed target. Uniform estimates transfer only on the verified R176 rough grouped Abel prefixes; other actual groups must establish their own support and energy conditions.

## B03 Remaining middle-amplitude barrier (explicit diagnostic)

For the complement |B_long(h/d)|<M one might use the full short-side second moment of R191, namely sum_{d,h}|S_d(h)|^2<=N^eps Q^2 E_a on A<Q. Actual mode count O(Q^2), bounded w(d)/d and Cauchy give
 |E_small_long| <= N^eps M Q sqrt(E_a).
This pays only sufficiently low long amplitudes, e.g. M<=N^(1-zeta-alpha/2-delta) at A<=N^alpha,Q<=N^zeta. At nominal A=N^.22, B=N^.78, Q=N^.5978, this means M<=N^(.2922-delta), whereas B02 pays all M>=N^.69. There remains a substantial actual middle-amplitude region; typical square-root B amplitude N^.39 is not covered. These are comparisons of sufficient upper-bound gates, not statements that the corresponding harmonic values actually occur or that the desired signed discrepancy is false. In particular the large-value covering cannot solve the full dense Q sqrt(N) barrier by itself. Need a genuine signed short/long correlation estimate on the remaining actual harmonic set. No new full rank or other nonclustered/mixed/smooth-radical consumer paid.

## Status

A01-A02 establish original W2 rational-center inverse frequency counting and direct strict payments of specified small-denominator rational arcs (including the central narrow arc) retaining the true nonzero congruence and whole original h interval. A03 retains the exact q_f inverse relation and records why it does not imply the dense small-G saving. B01-B02 strengthen the deterministic covering of all large values of the actual long polynomial by separated sampling and actual product-energy bookkeeping; payment threshold B*N^(-.09), without R193's B>=N^.30 condition, on the stated true grouped scales. B03 quantifies the unresolved middle-amplitude region. No complete F041 W4/G3/A10/A14/A19/A21 or F043 high-rank/nonclustered/P01/P13/P57/P62 closure. Complete paid Full87 ranks remain 27408/32768. No new external theorem or axiom, Lean edits, compilation, independent kernel replay or formula acceptance. construction_ready=false.
