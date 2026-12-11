# R209 — small-y unconditional W4 kernel completion and all-shell weighted physical harmonic gate

Baseline e67ddd518e105297b956bc56309729c61aeb34dc (R208); branch compare identical. DESIGN ONLY. Frozen 1106, S1/S2, literal rho, hTail, original four NumericGates and eight ClassicalInputs unchanged. Read original ana:W4-definition, ana:off-diagonal-kernel, ana:multiplicity, ana:bare-Cauchy-factor and ratio-table; R67 localized multiplicity, R83 primitive full-conductor small-difference payment, R61/R62 one-free rectangle and R208 joint harmonic moment. No new external theorem or axiom, production Lean edit, compilation or acceptance. The two new estimates are genuine original-kernel/local physical payments; neither dense full target is proved.

## A01 Direct original W4 signed kernel bound using complete b energy

Retain the exact original nonzero W4 contribution on a signed dyadic y-block, in the original kernel notation:
 K = sum_(y,z) beta(y,z) sum_(b,c:(c,bz)=1) psi(b/D) psi(c/C) e(mathfrak a*y*inv(z*b)/c).
Here y!=0, |y|~Y, z~Z, (mathfrak a,z)=1; D~UR, C~URS, Z~S^2 on the original nonempty boxes up to fixed support constants; the general upper estimates below keep actual D,C,Z. Original nonzero residue mathfrak a, original actual beta (independent of b,c), and true fixed smooth g=psi(b/D)psi(c/C) are retained. All scales polynomial in x=UV. Write E_beta=sum_(y,z)|beta(y,z)|^2. This is BEFORE the Poisson transform, not a bound on an arbitrary newly chosen spectral family. The estimate is for the actual signed sum of a whole y-block, with actual beta including all signs and coprime conditions.

For fixed c,y set P_c,y(b)=sum_(z:(z,c)=1) beta(y,z)e(mathfrak a*y*inv(b*z)/c) on unit b. Finite Cauchy over original b,c,y gives
 |K|^2 <= C_const D C Y * sum_(c~C,y) sum_(b~D:(b,c)=1)|P_c,y(b)|^2.
Smooth psi is bounded, supported on fixed dilates of its dyadic intervals; this justifies the positive enlargement of the squared sum, with constant factors. Each residue b mod c has at most O(1+D/C) lifts in the enlarged b interval. Thus enlarge only the nonnegative inner b square to all units modulo c at this multiplicity cost. This does not replace the original signed sum by a complete unweighted one.

Inversion b->inv(b) permutes the unit group. Expanding the complete square yields exactly the Ramanujan kernel
 c_c(mathfrak a*y*(z'-z)),
since both z,z' are units mod c and multiplication of the argument by inv(z*z') preserves the Ramanujan sum. The diagonal z=z' contributes phi(c) <= c. For z!=z' the integer P=mathfrak a*y*(z'-z) is NONZERO and of polynomial size, including when the phase is not primitive. Elementary inclusion-exclusion gives |c_c(P)|<=sum_(a|c,a|P) a, and therefore
 sum_(c~C)|c_c(P)| <= C_const C tau(|P|) <= x^eps C.
In this estimate the unit masks (z,c)=(z',c)=1 can be retained, and further positive deletions only reduce the envelope. The diagonal sum over c is O(C^2). For each y, Cauchy bounds (sum_z |beta(y,z)|)^2<=O(Z) sum_z|beta(y,z)|^2. Sum y to obtain
 sum_(c~C,y) sum_(b mod c unit)|P_c,y(b)|^2 <= x^eps C(C+Z) E_beta.
Consequently the direct, unconditional (within the original elementary divisor input) W4 signed-kernel estimate is
 |K| <= x^eps C sqrt(D Y (1+D/C)(C+Z)) sqrt(E_beta).
This handles all c on the actual block, non-squarefree, imprimitive residues and both y signs. No use of the original spectral polynomial or any of its uninstantiated fields is made in this estimate. It differs from R83's small k primitive-character selection on the W2/q-expanded carrier, and from R67's conditional localized spectral-polynomial bound.

## A02 Return localized actual beta multiplicity and explicit small-y gate

Use R67's proven localized original multiplicity on this exact beta array:
 E_beta <= x^eps (1+H/S) H S min(Y,F H S),
with actual y upper endpoint O(Y), original f~F, and H<=S on the original medium geometry. Inserting it into A01, in particular using the bound <=x^eps H S Y, gives
 |W4_offdiag,block| <= x^eps C Y sqrt(D (1+D/C)(C+Z) H S).
This is a direct absolute estimate of the SIGNED non-diagonal block, not an independent upper bound to multiply into the spectral estimate. The original normalized W4 budget is W*=U^2 R^2 S^3. A sufficient gate for this entire block is
 C Y sqrt(D (1+D/C)(C+Z) H S) <= W* x^-eta0
for fixed eta0>0 large enough that eta0/2 exceeds the original phase loss 5kappa and source normalization allowance sigma/10 plus the desired E2 sigma/2. All dyadic, divisor and Fourier logs fit in selectable eps as usual.

Illustration on the nominal slot scales used in R176:
 D=x^.401955995, S=x^.196084005, C=x^.598040000, Z=x^.392168010, H<=S, Y<=x^.090000000.
Then 1+D/C=O(1), C+Z=O(C), and the bound exponent is at most
 .5*.401955995 + 1.5*.598040000 + .196084005 + .09
 =1.3841220025.
The original W* exponent is 2*.401955995+3*.196084005=1.392164005.
Strict W4 reserve .0080420025, so its square-root return has reserve .00402100125 before the original phase/normalization costs; this easily exceeds those fixed tiny source losses on this illustrative parameter regime. This is an example of an unconditional local payment of all true W4 nonzero y in those small dyadic blocks; it is NOT an asserted census of actual occupied parameter boxes. Use the literal gate on other actual scales. Sum only the paid dyadic y-blocks, not a second estimate of the same blocks. At maximal Y near x^.3921, the same direct estimate is much too large; the remaining dense signed W4 kernel must use a genuinely stronger estimate or the original same-family S01--S08 binding. The accepted W2/W3 and conditional spectral consumers remain unchanged. No new A10/A14/A19/A21 provider or eight-field value; no reopening of paid diagonal or external theorem bodies.

## B01 General-N joint physical harmonic moment WITHOUT the short-index-less-than-modulus condition

Use the exact R208 physical one-free rectangle after the original R61/R62 rough/Brun/owner/Abel return, with all those actual prerequisites retained:
 E=sum_(q in Qset) rho(q) sum_(n in I) a_n sum_(v in J) [1_(c*n*v=N mod q)-1_(gcd(c*n*v,q)=1)/phi(q)].
N is any positive even target, c>0 a fixed original Brun divisor of polynomial size (c=N^o(1) in the actual use), n positive <=C X, J a fixed integer interval of positive v, actual short a_n independent of q,k,v. Write E_a=sum |a_n|^2, L=#support(a)<=C X. Keep actual gcd(N,q)=1 and own-unit mask gcd(c*n,q)=1; both original terms vanish if this fails. No squarefree, fixed-rank or power-of-two premise. q=1 has zero original error. On a shell q~Q let M be the actual number of q in its support (M<=C Q); empty shells zero. There is NO CX<Q condition in the following estimate.

Let T_q(k)=sum_(n:(cn,q)=1) a_n e(k*N*inv(cn)/q). For a fixed consecutive harmonic interval I_H of H>=1 integers (possibly clipped by centered frequency conditions per q, H<=C_const Q), enlarge only nonnegative |T_q|^2 to the entire I_H. Diagonal <=M H E_a. For distinct n,n' with both units, let r_q be the centered representative of N*(inv(cn)-inv(cn')) modulo q. The necessary relation is q|P_r, P_r=r*c*n*n'-N*(n'-n). Unlike R208, r_q=0 is now allowed.

If r_q=0 then q divides n'-n, because N,c,n,n' are all units modulo q. This is a fixed nonzero integer, so the number of actual q is <=tau(|n'-n|)<=N^eps. The geometric kernel for each is H. This part of the fixed-pair absolute sum is <=N^eps H<=N^eps Q. No zero-difference divisor count is used.

If r_q!=0 and P_(r_q)!=0, each fixed signed r has at most N^eps possible q by the actual nonzero integer divisor count. The interval geometric kernel is <=min(H,C_const Q/|r|). Sum r over 0<|r|<=C_const Q, giving <=N^eps Q (absorbing log). This is the R208 argument unchanged on the nonzero switched integers.

If r_q!=0 and P_(r_q)=0, the rational degeneracy from R208 applies exactly: writing n=g*u,n'=g*v,(u,v)=1 gives r*c*g*u*v=N*(v-u), hence uv|N. For every fixed n there are at most tau(N)^2 actual n' in this relation, since u|n,u|N,v|N determine g,n'; the relation is symmetric. Use the trivial M H bound for each pair, and row/column degree <=tau(N)^2 to sum |a_n a_n'| by 2|a_n a_n'|<=|a_n|^2+|a_n'|^2. This entire contribution is <=N^eps M H E_a. This counts all exact rational exceptions, without requiring that their rational r be integral in the upper count.

For the nonexceptional offdiagonal pairs sum (sum|a_n|)^2<=L E_a, not the full length if actual support is sparse. Combining all disjoint cases gives
 sum_(actual q~Q) sum_(k in I_H, actual clipped) |T_q(k)|^2
 <= C_eps N^eps (M H+Q L) E_a.
For intervals with H>C_const Q one may instead retain (Q+H)L in place of Q L; the applications below only require centered dyadic harmonic blocks with H<=C_const Q. The bound applies to the actual q support or any subset, not an enlargement of its signed weights. All constants uniform on the original polynomial size bounds; the divisor losses can be made selectable eps. In particular R208's Q(H+X) bound holds on ALL shells, including q<=C X. This is a genuinely stronger domain than R208, not an assumption that short inverse residues are distinct.

## B02 Actual weighted physical shell estimate and full-shell sparse-weight dispatch

For every actual signed dyadic nonzero harmonic block H<=|k|<2H (exact clipping at half of q), the original sharp interval Fourier coefficient dJ_q(k)=q^-1 sum_(v in J)e(-kv/q) satisfies |dJ_q(k)|<=C/H. Let W_Q=sum_(q in actual shell)|rho(q)|^2, not an invented weight. Cauchy on the actual signed discrepancy, followed by the positive enlargement of its short energy in B01, gives
 |E_(Q,H)| <= C_eps N^eps sqrt(W_Q E_a) sqrt(M+Q L/H).
Indeed sum_(q,k)|rho(q)dJ_q(k)|^2<=C W_Q/H, while B01 bounds the other square. The original |rho|<=1 implies W_Q<=M<=C Q but need not be substituted until the return. This bound remains valid on every actual harmonic subset (the Cauchy squares can be enlarged). It requires no smoothing and includes all shells, not only q>C X. When the actual free interval has length Jlen, one may multiply the bound by min(1,H*Jlen/Q) up to constants, using the additional exact trivial |dJ_q(k)|<=Jlen/q. No assumed relation between the sharp endpoints and H.

The original zero-frequency correction remains the exact primitive mean, bounded as in R208/R61 by
 |E_zero| <= (sum|a_n|) sum_(q in actual shell)|rho(q)| tau(q)/phi(q),
not silently set to zero. On the original divisor-bounded rectangle E_a<=N^eps X, L<=C X, the original totient/divisor input and |rho|<=1 give N^eps X over all shells. The original q=1 term is zero. Thus any shell with
 W_Q E_a (M+Q L) <= C N^(2-2eta0)
for fixed eta0>0 has a complete nonzero-frequency estimate O(N^(1-eta0+eps) log N), including LOW and MIDDLE frequencies, by taking H>=1 and summing O(log N) dyadic blocks. This is a sufficient genuine full-shell criterion on actual weights/support; the original rough-gap and Abel losses of R61/R62 can be restored with stronger log precision, or the fixed power reserve absorbs the fixed N^o(1) factors after the original chosen Brun order. Do not assume the criterion from mere q support cardinality unless actually verified.

For example X<=N^.5, Q<=N^.6, E_a<=N^eps X, L<=C X: on any actual shell with W_Q<=C N^.39, the second square-root term at H=1 has exponent (.39+.5+.6+.5)/2=.995; the first is at most (.39+.5+.6)/2=.745. It therefore pays the whole shell with strict .005 power reserve before selectable eps, even if M~Q. A sufficient special case is actual cardinality M<=C N^.39. This is not a measured property of the frozen rho and no such coverage is reported. On dense unit-scale weight W_Q~Q, the high-frequency R208 estimate is recovered, now without CX<Q; in particular X<=N^.5,Q<=N^.6,H>=N^.21 is paid on every actual shell with that harmonic block, not merely shells with Q>C X. On the unrestricted dense shell with H=1 the bound can still be N^1.1; the generic low/middle-frequency estimate for wider one-free rows remains unproved. R62's full one-free gate X<N^(7/15) is not extended to all wider rows by this weighted criterion. No claim of complete P01/P13/P57/P62, Full87 high raw remainder, new ranks or certified physical family coverage.

## Status

A01-A02 give a direct original signed W4 kernel estimate for small y, using complete b energy, Ramanujan divisor averaging and actual localized beta norm, without the spectral polynomial. Explicit nominal strict reserve .0080420025 at W4 level; no generic largest-y dense closure. B01-B02 remove the short-index modulus separation from the R208 all-target harmonic moment and retain the actual shell count, actual short support and physical rho squared mass. This yields a complete local shell payment under an explicit sparse-weight criterion and an all-shell high-harmonic payment; no actual remaining-shell census or general low-middle bound. All estimates source-level only. No new external theorem, axiom, production Lean edits, compile, kernel replay or formula acceptance. F041 same-family spectral root and generic dense W4 remain OPEN; F043 full raw high remainder and exhaustive consumers remain OPEN. construction_ready=false. A/C/G19 unchanged.
