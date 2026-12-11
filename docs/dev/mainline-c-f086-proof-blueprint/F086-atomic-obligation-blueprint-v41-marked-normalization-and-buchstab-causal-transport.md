# F086 V41 — marked normalization and causal Buchstab transport of defects

Baseline V40 c653ce0cb13d7cda6b392a679856d585622780fc. DESIGN ONLY. Preserve E=false, ALL16, H248, n48, K0/B48, K*=6.761767, four seed steps, original 70/36 actions and all signed occurrences. No Lean code/build or numerical replay. Source: frozen argument.tex lines 630–736, numerical-appendix.tex finite defect recurrence, sieve-appendix.tex finite-feedback, finite-seed and feedback-error (paper ref b09e5791235ea2249ebc100db9d728251b276efa). This is a concrete mathematical transport lemma and induction interface, not a proof of the missing actual ordinary/positive count suppliers.

## 1. Actual marked normalization, not pointwise prime distribution

Fix a positive marked family of bounded rank, original common total Q=N^lambda, L=lambda-log_N B>=ell>0, alpha=(1-log_N B)/L>=2, all original marks >=N^a for fixed a>0. Parent atom weight d_B=4 li(N) sigma(B) C_BN/(phi(B) L log N); Theta_Q=sum_B d_B. Retain each original labelled occurrence (if multiple marks yield B, sum its nonnegative weights). For one new prime q, e=log_N q=Lu, q not dividing BN, q>2, exact ratios are
 C_BqN/C_BN=(q-1)/(q-2), phi(Bq)/phi(B)=q-1, L'=L(1-u).
Thus child atom weight divided by d_B is EXACTLY 1/((q-2)(1-u)). For two distinct q1,q2 prime to BN it is 1/((q1-2)(q2-2)(1-u-v)). Do not replace C_BqN by C_BN at finite N or reset total Q. These identities follow immediately from F001/002 singular factor and finite Euler totient product.

Uniform reciprocal-prime measure: for exponents t in fixed compact [a',M] with a'>0, mu_N=sum 1/p delta_(log_N p) converges on intervals to dt/t; cumulative monotone functions converge uniformly by fixed finite mesh and continuity of log(t/a'). Replace 1/q by 1/(q-2) at cost O(N^-a') times bounded reciprocal mass. For q|BN the count of distinct primes above N^a' is <=rank(B)+1/a'; their reciprocal mass is O(N^-a'). For two primes exclude q1=q2 at cost <=O(N^-a') times bounded reciprocal mass. No removal of multiplicities of distinct labelled old prefixes. Changing coordinates e=Lu gives de/e=du/u. With L in a compact interval and u bounded below and 1-u or 1-u-v bounded below, integration against the continuous rational kernels is uniform in B: fixed meshes in u,v, uniform reciprocal-interval convergence for their images [L u_l,L u_r], and uniform continuity of kernels. For the finitely many action domains with affine boundaries and rational child arguments, partition by a fixed mesh and bound proper boundary strips by O(mesh) (zero area/length). A structural equality of an argument on an entire piece is handled with literal endpoint lookup, not discarded. Hence for each fixed parent family and directed step profile g on these domains,
 sum_child d_child*g = sum_B d_B*(integral g du/[u(1-u)] + o(1))
and analogous pair formula. The uniform o(1) is multiplied by sum_B d_B, using nonnegativity. If g depends on B through alpha use a fixed compact approximation or the original uniform alpha>=2 envelope; do not assert uniform convergence for arbitrary moving discontinuities. For the defect tables g depends only on the listed action arguments and closed-cell convention. This derives the weights appearing in W1/W2, without a distribution result for an individual B.

For fixed positive prime-box families, Theta_Q/H_N has a finite limit: C_BN/C_N=1+O(N^-a), phi(B)/B=1+O(N^-a), and
 Theta_Q/H_N =4*(li(N)*log N/N)*sum_B sigma(B)(C_BN/C_N)/(phi(B)L).
Apply the fixed product reciprocal-prime measures to 1/L times actual bounded piecewise-continuous positive family weight; remove collisions and target factors as above. Limit positive iff actual limiting weighted mass positive. Thus absolute o(H_N) becomes o(Theta_Q) only for positive-mass fixed families. On zero-mass admitted families use the ordinary upper baseline with bounded kernel and absolute o(H_N), or a positive-product estimate where appropriate; lower bound zero. Do not divide by Theta_Q=0, and do not claim uniform relative error for arbitrary N-dependent weights.

## 2. Exact cutoff transport for action targets and seed

Let Phi_s be the original positive marked count at cutoff N^(L/s) with the same parent marks and Q. For 1<=s<=t, least-prime partition gives exactly
 Phi_s = Phi_t - sum_{N^(L/t)<=q<N^(L/s)} Phi_child(q; cutoff q).
This uses weak roughness, so repeated least prime is permitted in the remainder; if the original ordinary child requires squarefree marked words, only collisions with old marks and repeated factors are removed with the manuscript absolute power-saving estimate. The unit n=1 belongs to both sides and cancels.

Suppose a defect D>=0 at t<=5 is already proved on the actual positive parent (not just numeric action). To propagate D to any admitted s<=t, restrict the subtracted nonnegative count to children with argument w=L'/e=1/u-1>=2, i.e. u<=1/3. All those children have 2u<=2/3<1, and q below the parent physical ceiling since q<N^(L/s). Parent old gates retained; selected-complement equals full square after last selected mark. Child cutoff q and same Q; alpha'=1+(alpha-1)/(1-u)>=2. Apply ordinary lower count (no defect needed) only on those admissible children. By section 1, the subtracted normalized mass is at least
 integral_{max(2,s-1)}^(t-1) A_-(w) dw/w
with empty integral zero; u=1/(w+1) and du/[u(1-u)]=-dw/w. This is exactly A_+(t)-A_+(s) by the linear sieve delay equation, zero extension of A_- below 2 and A_+=1 on [1,3]. Therefore
 Phi_s <= (A_+(s)-D)*Theta_Q+o(H_N)
in the fixed-family limiting sense. This fixes a potentially invalid shortcut: mere Phi_s<=Phi_t does not transport the SAME defect if A_+(s)<A_+(t). For seed t=S=11/5, A_+ constant, monotonicity alone is sufficient. For actions with t>3 use the displayed Buchstab baseline payment, not monotonicity alone. No new analytic theorem beyond existing ordinary lower count and its delay identity. If actual root s varies within a closed cell, directed refinement must ensure its full physical ceiling/gates; the transport proof applies uniformly on the fixed admitted pieces.

## 3. Positive Buchstab transitions using only preceding generation

For admitted s in [2,5], compare to cutoff N^(L/6) at same parent. It is below original ceiling; ordinary upper/lower base at 6 must be supplied even though defect arrays stop at 5. Exact identity as section 2 with t=6. For upper candidate use lower child at w>=2 and ignore w<2; integrate A_- plus h_m. For lower candidate use upper child on w in [s-1,5], subtract its A_+-H_m bound. Delay identities:
 A_+(6)-A_+(s)=integral_max(2,s-1)^5 A_-(w) dw/w,
 A_-(6)-A_-(s)=integral_(s-1)^5 A_+(w) dw/w.
This gives precisely H_candidate=integral_max(2,s-1)^5 h_m(w)dw/w, h_candidate=integral_(s-1)^5 H_m(w)dw/w.

Child geometric checks: u in [1/6,1/s], L'=L(1-u), alpha'=1+(alpha-1)/(1-u), cutoff q with child argument w=1/u-1. Old selected slots and total Q unchanged. For upper comparison u<=1/3 gives uniform full-square reserve. For lower comparison at s=2, u may approach 1/2; do NOT assert a uniform strict square reserve on the entire closed domain. Work on u<=1/2-epsilon; full-square reserve >=2 ell epsilon, and inherited selected-square condition follows. Keep excluded strip 1/2-epsilon<u<=1/2 as a positive cost. For its unsigned mass fix B,q and count residual r<=N/(Bq) with P^-(r)>=q. Since alpha>=2, (alpha-u)/u>=3 here and <=1/(ell*(1/2-epsilon)), a fixed compact interval. V39 uniform rough-number bound gives <=C N/(Bq log N) plus unit payment. Sum q in the moving strip by uniform reciprocal-prime estimate to obtain O(epsilon)*N/log N*sum_B sigma(B)/B+o(N/log N*sum_B sigma(B)/B). Each residual has fixed bounded rank because q>=N^(ell/3); unit residual has fixed power gap (1-log_N B-e)=L(alpha-u)>=3ell/2. Transfer positive cost via actual manuscript positive product proposition with original upper rho and admitted source profiles, as in RA12/RA13 (for recursive leaves not implied by V40 root-only Medium simplification). Compared to H_N the strip upper cost is O(epsilon) for fixed bounded-mass parent; on positive-mass families it is O_parent(epsilon)*Theta_Q. Take N->infinity before epsilon->0. If using strict inherited ceiling walls, apply the same argument on boundary strips where the new prime approaches parent cutoff; equality on structural clamp is retained by directed comparison, not deleted. For zero-mass families use absolute bounds. This gives a proof of the causal transport with shared source licences explicit. Not a completed recursive switched supplier.

## 4. Directed discrete target map, no re-enumeration

Grid C_i=[1+i/50,1+(i+1)/50], denominator Qnum=2^80 (distinct from total level Q). For any s in C_i, s-1<=i/50+1/50; lower integral boundary is the left endpoint of C_(i-49). For i>=50 the upper candidate starts at max(50,i-49), lower at i-49. Nonnegative prior values and weights mean truncating to that complete suffix yields a lower bound for EVERY s in C_i. Shared endpoints use min of adjacent entries; isolated knots have zero mass in nonconstant integration, but point children or structural constant argument use actual min, not an arbitrary adjacent value. Action target right endpoint <=s_action uses section 2. Every floor of a nonnegative weighted product reduces the result; signed base must already be a directed lower endpoint. Division by positive integer d preserves inequalities even for negative candidate base (use floor, not truncation toward zero). Max with prior entry is sound only because both are bounds for the SAME count and admissibility; no sum of alternative defects. Seed initial floor from the certified J4, with t=S comparison licensed. Induction on m uses exclusively prior H_m,h_m. At m=248 obtain desired pointwise-in-argument envelope of actual averaged marked inequalities, conditional on all local suppliers and actual action certificate correspondence.

## 5. Atomic ledger and dependency boundary
BT01 singular factor product, phi multiplicativity -> exact singleton normalization.
BT02 distinct appended primes -> exact pair normalization.
BT03 PNT reciprocal measure + compact exponent ranges -> uniform interval sums.
BT04 fixed old rank and cutoff -> target/mark/repetition collision payment in normalization.
BT05 fixed action cells + BT01-04 -> positive one/pair integral measures.
BT06 fixed bounded positive marked boxes -> Theta_Q/H_N finite limit; positive/zero distinction.
BT07 least-prime partition -> exact cutoff identity.
BT08 ordinary lower supplier + child square/ceiling -> directed baseline subtraction on admitted children.
BT09 delay equation + BT08 -> action defect transfer to entire target closed cell.
BT10 ordinary bases at 6 + least-prime identity -> causal Buchstab expressions.
BT11 strict square endpoint strip + actual positive supplier -> directed lower transition at s=2; conditional, shared recursive positive licence remains open.
BT12 grid arithmetic + nonnegative weights -> correct suffix formula.
BT13 floor directions + min at knots + same-count max -> directed discrete generation.
BT14 seed analytic supplier + all actual W1/W2 base/child licences + BT09-13 -> H248 arithmetic envelope. OPEN until suppliers bound.
BT15 actual n48 branch choices + H248 + RA15 -> F086. OPEN.

BT01-07,12-13 are explicit mathematical algebra/measure arguments with the manuscript classical inputs identified. BT08-11 are conditional count transport; no new external theorem and no asserted Lean pass. Need actual Seed/W1/W2 21-term signed base licence, recursive positive switched surfaces, shared F041/F043 and F023/F037, exact original ordinary coefficients/endpoint density, and n48 directed row semantics. No scope expansion, no numerical replay. F086 DESIGN_OPEN / construction LOCKED.
