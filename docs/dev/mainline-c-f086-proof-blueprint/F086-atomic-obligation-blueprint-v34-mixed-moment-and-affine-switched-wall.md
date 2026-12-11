# F086 V34 — fixed mixed moments and affine switched-wall reduction

Baseline V33 202b364f64293dd7cb2bb1879260a4c9bc79d875. DESIGN ONLY, no Lean code/build, no numeric replay. Preserve S1 E=false, original 16 policies, complete negative domain, Seed/H248/n48/K0/B48. Frozen source b09e5791235ea2249ebc100db9d728251b276efa, distribution-coefficient-completion-20261010.txt §§4–7 and distribution-prime-product-completion-20261010.txt §§4–5. V23 exact terminal and source P5ZU1011OriginalFallbackPositive.lean rankWeight are retained. This supplies elementary shifted moments and a general local positive-count smoothing lemma for fixed affine log geometry. It does not prove arbitrary sharp signed PP, the actual high-rank whole-box compiler or F041.

## 1. Short-interval fixed divisor moments (elementary)

For integer r>=2, d_r(n) counts ordered positive factors a1...ar=n. If n<=C*N, choose one largest factor (first index among ties). It is >=n^(1/r), so product d of remaining factors <=n^(1-1/r)<=(CN)^(1-1/r)=Y. For each index and ordered r-1 tuple of product d<=Y, the largest factor lies in an interval of length |I|/d when n in I. Dropping its maximality only enlarges a positive sum. At most |I|/d+1 integer choices. Therefore
 sum_(n in I,1<=n<=CN) d_r(n)
 <=r[|I| sum_(d<=Y)d_(r-1)(d)/d +sum_(d<=Y)d_(r-1)(d)]
 <=r[|I|(1+log Y)^(r-1)+Y(1+log Y)^(r-2)]
by V33 LB09/10 (rank-one case d1=1). For r=1 use |I|+1 directly. This is uniform over interval endpoints, including shifted intervals and clipped positive range. No unproved short interval theorem.

For fixed nonnegative integers R,S, set r=2^(2 max(R,S,1)), K_mom=r. By local subset injection V33, tau(n)^(2R),tau(n)^(2S)<=d_r(n) (padding with units if lower rank; or exponent monotonicity). Take retained local complete scale c*N^(1-kappa0)<=x<=C'N, |I|<=C''x, m positive <=C'''N, kappa0<1/(2r). Then Y<=O(x*N^(-1/(2r))) and each interval sum above <=O(x*(1+log N)^(r-1)). Mapping m->|N-m| for m!=N splits into two monotone injective translates/reflections of intervals of length O(x); positive shifted values <=(1+C''')N. Cauchy Schwarz gives
 sum_(m in I,m!=N) tau(m)^R tau(|N-m|)^S <=C_RS*x*(1+log N)^(r-1).
If m=0 not a source product, exclude; m=N handled separately (no tau(0)). Source parameter order coefficient completion §7 kappa<=1/(2 K_mom), kappa0<kappa/[4(1+kappa)] suffices. Constants fixed before N, no averaging over N. This derives the original near-linear shifted moment, not a non-diagonal spectral estimate.

## 2. Fixed log Fourier tail and beta truncation

For a compactly supported smooth w(z1,...,zd) on fixed-size log rectangles, let D_w=sum_(S subset [d])||partial_(2S)w||_1. Integrate by parts in selected coordinates (boundary terms zero) to bound product_j(1+xi_j²)*|w_hat(xi)|<=D_w with transform e^(-i z·xi). Inversion normalization (2pi)^-d. L1 norm <=D_w/2^d. On complement of [-H,H]^d use union and int_H^infty(1+t²)^-1 dt<=1/H; normalized tail sup <=d*D_w/H (loose). d<=6*kstar fixed; chain rule for smooth trim and dyadic group factor gives fixed log-power D_w from actual profiles. Do not differentiate sharp source indicators. Original Poisson/Fourier inversion inputs still bind exactly.

For tail at each complete integer m, group HB/source tuple weights using fixed divisor powers tau(m)^R times fixed logs (Lambda/log prime factors and all truncated slots bounded; fixed rank), not a growing divisor order. With actual modulus coefficient |rho(q)|<=C tau(q)^J log^L N, for m!=N, q|N-m implies tau(q)<=tau(|N-m|); number of divisors <=tau(|N-m|). Thus absolute congruence sum <=log^L N times mixed moment in §1 with S=J+1. For exact mean use sum_(q<=D)|rho(q)|/phi(q)<=fixed log power by V33. At m=N use tau(N)^R*sum_(q<=D)|rho(q)|<=N^(Theta+epsilon) for fixed Theta<1 and eps small by V31. This includes Fourier tail at product=N even when actual source has m<N, since smooth HB rectangle may include it. Hence absolute total norm of discrepancy (after grouping, before Fourier tail multiplication) <=x*log^L' N plus fixed power exceptional. To compare latter to x need Theta+eps<1-kappa0; original retained support and kappa0 margin guarantee this, or pay separately at global N scale. Choose H=log^B N with B>A+L'+deg(D_w)+2; then tail O_A(x/log^A N) (or global N scale as allowed). Retained Fourier integral has total absolute coefficient mass <=D_w/2^d; restore uniform medium or long estimates at stronger fixed log exponent. Do not discretize all frequencies or claim constants by finite max over varying frequencies.

For one-bounded extension of Medium beta if starting theorem only provides beta<=1 (current raw MediumAdmissible actually permits tau^B): let beta obey |beta(m)|<=tau(m)^B and beta_large=beta*indicator |beta|>Lcut, Lcut=log^Ccut N. Pointwise |beta_large|<=tau(m)^(2B)/Lcut. alpha unchanged. For every complete n=u*m, tau(m)<=tau(n), and ordered factor count <=tau(n) (fixed ranks add fixed powers). Thus deleted nonzero congruence contributions <=Lcut^-1*log^L N * mixed moment with fixed R,S, exact mean same fixed log payment; product=N isolate as above (can ignore Lcut^-1). beta_small/Lcut one-bounded and retains exact support, alpha SW unchanged; multiply signed estimate by Lcut after asking stronger log exponent. No growth of divisor order with Ccut. Order: determine actual moment orders before kappa, then choose Ccut and Fourier H after requested accuracy, before N. The raw existing F041 target with beta<=tau^B need not truncate; choose truncation ONLY if actual proven F041 theorem is one-bounded beta. This is not a substitute for F041's spectral proof.

## 3. All-slot affine walls of positive switched product sources

Let fixed labelled rank k>=1, source tuples p_i prime, each p_i>=N^eta, product m<N, fixed nonnegative weights bounded by A, finite original occurrences. Target P_N counts prime complement N-m, M_N is unsifted labelled mass. This includes actual V23 switched rank words with ordered prefix and canonical suffix, provided original geometry is a finite Boolean combination of affine inequalities in t_i=log_N p_i plus the strict product condition and any actual finite original masks. Do not apply to arbitrary rankWeight arithmetic filters. V33 repeated-prime bound handles proper equality diagonals; unit suffix has fixed smaller rank (not rank zero source).

Consider affine wall |sum_i a_i t_i-c|<=h where coefficients are not all equal. Select distinct indices i,j with a_i!=a_j; eliminate j, leaving B=prod_(v!=j) p_v, S=sum_(v!=j)t_v. For fixed h>0, discard products m<=N^(1-h) using elementary representation count <=sum_(m<=N^(1-h))tau(m)^k<=O_eps(N^(1-h+eps)), choose eps<h/2. This is o(H_N) AND o(N/log N), even for prime-complement count by trivial indicator<=1. No PP invoked. This trim is ONLY for strip payment; it does not change original analytic kappa0 or coefficient. For retained products, 1-h<sum_i t_i<1, so
 |sum_(v!=j)(a_v-a_j)t_v - (c-a_j)| <= (1+|a_j|)h.
This is a proper affine strip in remaining k-1 coordinates, coefficient a_i-a_j!=0. Any actual tuple implies X=N/B>p_j>=N^eta, hence residual floor eta. All old primes>=N^eta. Drop all other restrictions on last slot and bound positive count of p_j=r prime with P=N-Br prime by V28 two-linear-form finite sieve, using rough cutoff N^eta for prime r (and P small exception globally). No need original ordering after positive overcount. Uniform per-prefix bound <=C C_N N/(B log²N) for P>y and globally small output o(H_N) by divisor-count argument V28. For unsifted mass use V33 single-form version, #r<=C N/(B log N). Reciprocal prime mass of remaining proper strip is O(h) by V27 PS11: fix all other coordinates, fiber i length <=2(1+|a_j|)h/|a_i-a_j|; finite fixed boxes before N and reciprocal PNT. Hence
 limsup P_N(wall h)/H_N <=C_wall h,
 limsup M_N(wall h)/(N/log N) <=C'_wall h.
Constants independent of h, apart from the eventual threshold for discarded short products; take N limit first, h->0 after. This works even if wall involves ALL cofactor coordinates rather than old marks only. k=1 has no unequal-coefficient wall. Repeated primes in labels are allowed in the upper overcount; exact original ownership remains outside discarded strips. The small P argument counts bounded ordered prefix factorizations of N-P, not arbitrary q-tuples.

If all a_i equal a0, wall is a condition on complete product exponent only. If a0=0, predicate is structurally constant and evaluate exactly, never discard as null. If a0!=0 and c/a0!=1, choose h and short trim small enough that strip disjoint from retained sum t near1; any discarded products are already power-small. If c/a0=1, strip of fixed log width is NOT small (V33). Evaluate actual strict product wall on m<N: for predicates on sum relative to1 the truth is constant on this domain, except equality impossible. Use relative product boundary (1-delta)N<m<N, not exponent strip, for smooth support of m<N. V33 PB01–04 pays that boundary. If chosen smooth majorant on inner retained source would include m>N, instead use inner approximation with support within m<N and pay omitted actual positive count/mass. No sign assumption on an arbitrary signed sieve coefficient.

## 4. Explicit finite smooth transfer for positive switched counts

Fix finite actual affine domain D in t_i, including n48 row selection fixed before N, source ordering and cutoff inequalities, fixed rank. First evaluate constant predicates and all-equal complete-product conditions exactly as §3. Write remaining Boolean combination as disjoint truth assignments of finitely many affine atoms (not disjoint smooth pieces yet). Choose fixed h>0; for each truth assignment use product of smooth step s(L(t)/h) for each required positive sign and s(-L(t)/h) for negative, with s=0 on <=0 and s=1 on >=1. For inclusive endpoints set same interior approximation; discrepancy supported on |L|<=h. For distinct assignments at least one opposite sign step gives disjoint nonzero support, so sum over allowed assignments w_h in [0,1], w_h<=indicator D on actual prime tuples (including equality decisions; those omitted proper walls paid §3). Multiply by inner relative product cutoff chi_delta(m/N) equal1 for m<=(1-2delta)N and 0 for m>=(1-delta)N. Also retain positive prime floor by original affine atoms with small margin; all derivatives in individual log coordinates are bounded by finite constants for fixed h,delta, since t_i=log p_i/log N and m/N derivatives bounded on support. If structural affine equality is identically true, evaluate, not use a zero-width smooth factor. If nonconstant equality domain only, actual count/mass=o(H_N),o(N/log N) from §3 (or product/diagonal handling). For actual mask not affine do not pretend it has this representation.

Then 0<=P_N(D)-P_N(w_h chi_delta)<=sum of actual wall/boundary positive counts with normalized limsup O(h+delta), and same unsifted mass. Consequently if actual smooth positive U receiver at exact K<=K0 is available for these weights, P_N(D)/H_N <=K0*limsup M_N(D)*log N/N +O(h+delta) (plus arbitrary receiver error), pass h,delta->0 AFTER N. No need to prove signed PP of D itself to derive upper actual count. Same argument preserves lower/upper positive source comparisons when appropriate; never use to remove a sharp wall inside signed ordinary Rosser without actual proof. V11 rounded physical coefficients and their density comparison stay unchanged.

Bind actual V23 n48 fixed switched domains: old four marked coordinate region is jointSelector E=false with finite fixed tag row, quotient rough cutoff z is old second prime, suffix canonical nondecreasing (original primeFactorsList order verify), each suffix prime>=z, rank<=11, product<N. Once source geometry dictionary proves these affine conditions are exact (including any original prime divisibility/exclusions; E=false removes only pair mask), §3/4 apply. WSeed and W1/W2 actual switched domains require separate exact original label dictionary, not inferred from prime floor alone. Source P5ZU1011OriginalFallbackPositive specialized to historical fallbackTuples, must generalize finite carrier to chosen V23 row subset; no new numerical replay. Remaining sharp switched compiler licence is the ACTUAL smooth coefficient support and whole-box selected/W gates (source coefficient completion §3–7). This note separates smoothing from those arithmetic gates.

## 5. Atomic nodes and remaining boundary

| ID | Direct inputs | Single output |
|---|---|---|
| MM01 | ordered r factors, largest owner | remaining product<=n^(1-1/r) |
| MM02 | integer interval count | interval d_r bound |
| MM03 | V33 fixed harmonic/divisor sums | near-linear interval log bound |
| MM04 | shifted interval map, Cauchy Schwarz | mixed tau moment |
| MM05 | actual fixed moment order | permissible kappa0 reserve |
| FT01 | compact C^(2d) profile, integration by parts | Fourier product decay |
| FT02 | integral/union bound | uniform L1 and tail |
| FT03 | fixed divisor representation, MM04 | absolute nonzero modulus-tail payment |
| FT04 | actual cap Theta<1, m=N | exceptional product payment |
| FT05 | fixed profile norms, stronger log exponent | Fourier restoration conditional on true uniform blocks |
| BT01 | beta divisor bound | deleted beta pointwise loss |
| BT02 | MM04, FT04, exact mean | beta truncation error |
| BT03 | uniform one-bounded beta estimate if used | restore log cutoff |
| AW01 | positive labelled product rank | short product o(H_N),o(N/log N) |
| AW02 | unequal affine coefficients, retained product | proper projected wall |
| AW03 | last prime floor | X>=N^eta |
| AW04 | V28 two-form/V33 one-form | actual per-prefix positive count/mass |
| AW05 | reciprocal PNT and V27 fiber bound | full-slot affine wall O(h) |
| AW06 | all equal coefficients | structural/complete-product case split |
| AW07 | V33 relative boundary | product smooth cutoff error |
| AW08 | finite truth assignments, smooth step | inner smooth positive weight |
| AW09 | AW05–08 | sharp positive count/mass transfer |
| AW10 | exact original label/geometry dictionary | actual V23 and W action admission (OPEN binding) |

MM01–05, FT01–04, BT01–02, AW01–09 explicit math; FT05/BT03 conditional actual uniform blocks; AW10 exact source binding open. Need actual F041, full F043 low-rank BV and whole-box licences, sharp same-rho F023/F037 K<=K0 or exact recost, ordinary density source bindings, real Seed/W/H248 recurrence and numerical semantic verification. No new external assumption or proof of F041 claimed; no new Lean/compile, no numeric replay. F086 DESIGN_OPEN / construction LOCKED.
