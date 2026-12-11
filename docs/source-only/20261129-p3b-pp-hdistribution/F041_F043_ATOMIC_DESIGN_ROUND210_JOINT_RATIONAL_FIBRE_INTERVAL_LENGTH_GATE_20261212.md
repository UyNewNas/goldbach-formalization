# R210 — joint rational-fibre W4 completion and interval-length adaptive physical full-shell bound

Baseline 2b8f5d8a365414af5dd546bbedfc6e6d5fc9321b (R209); branch compare identical. DESIGN ONLY. Frozen 1106, S1/S2, literal rho, hTail, four NumericGates/eight ClassicalInputs unchanged. Read R209, R67 localized multiplicity, R208 general-N harmonic moment, R61/R62 actual one-free return, original ana:W4-definition and ana:off-diagonal-kernel. No new external theorem or axiom, Lean edit, compile or acceptance. This round obtains a stronger joint completion on part of the actual nonzero W4 carrier and improves the sufficient F043 full-shell gate with the literal interval length. Neither generic dense complement is proved.

## A01 Joint (y,z) completion on the original signed nonzero W4 kernel

Retain precisely R209's original kernel
 K = sum_(y,z) beta(y,z) sum_(b,c:(c,bz)=1) psi(b/D) psi(c/C) e(mathfrak a*y*inv(z*b)/c).
Actual signed nonzero y~Y, positive z~Z, (mathfrak a,z)=1, nonzero fixed mathfrak a, all polynomially bounded. Actual beta independent of b,c, original signed weights and original fixed dyadic smooth factors retained. Let beta_0 be beta restricted to any specified subset of these (y,z) independent of b,c, with zeros elsewhere. Define E=sum |beta_0|^2, L=#support(beta_0), and exact positive rational-fibre mass
 R_beta = sum_(r in Q) (sum_(y/z=r)|beta_0(y,z)|)^2.
Only actual finite rational values appear. All norms here are on the SAME selected coefficient array. This is a signed additive block of the original offdiagonal contribution, not a mask on its Cauchy square.

For each c,b unit set
 P_c(b)=sum_(y,z):(z,c)=1 beta_0(y,z) e(mathfrak a*y*inv(z*b)/c).
Unlike R209 do NOT take Cauchy separately at each y; retain the whole sum of actual beta_0 over both coefficient variables. Cauchy on the original b,c sum gives
 |K_0|^2 <= C_const D C * sum_(c~C,b~D:(b,c)=1)|P_c(b)|^2.
Extend only the nonnegative square to the full unit b period modulo c, with lift multiplicity O(1+D/C), since both variables lie in fixed dyadic support dilates. Expansion after inversion b->inv(b) gives the exact Ramanujan factor
 c_c(mathfrak a*(y*z'-y'*z)),
because z,z' are units and multiplication by inv(zz') preserves that sum. The same statement holds for imprimitive mathfrak a*y and nonsquarefree c; no primality or squarefreeness restriction is added.

For the rational equality y*z'=y'*z the Ramanujan sum is phi(c), and its absolute sum over c is O(C^2). Sum all these coefficient products by R_beta. For nonzero y*z'-y'*z, the integer multiplied by nonzero mathfrak a remains nonzero and polynomially bounded. R209's elementary Ramanujan divisor average gives sum_(c~C)|c_c(P)|<=x^eps C. Both actual z-unit masks may be retained; dropping them only in the positive absolute envelope is harmless. The total absolute coefficient product for these nonzero rational differences is at most (sum|beta_0|)^2<=L E. Hence
 sum_(c~C,b mod c unit)|P_c(b)|^2 <= x^eps C [C R_beta+L E],
and the original signed return is
 |K_0| <= x^eps C sqrt(D(1+D/C)) sqrt(C R_beta+L E).
This is a joint rational-fibre estimate; R209 instead separates y and costs a factor Y in its Cauchy step. The equality contribution is a rational equality of DIFFERENT coefficient pairs, not merely the original h1*s1=h2*s2 diagonal. That original diagonal remains separately paid as in the frozen source. No generic estimate R_beta<=E is asserted. All exact rational collisions are included, so no false nonzero divisor argument at equality.

## A02 Entire specified small gcd sector of medium-sized y

Select every actual coefficient (y,z) in the block with gcd(abs(y),z)<=T, T>=1, independent of b,c. On each reduced rational value y/z=a/b, b positive, a nonzero, gcd(abs(a),b)=1, the actual pairs have y=j*a,z=j*b with j=gcd(abs(y),z) a positive integer <=T. Thus the fibre has at most floor(T) pairs, irrespective of the signs, exact y,z dyadic endpoints and actual multiplicities inside beta. Cauchy within each rational fibre proves R_beta<=T E. More generally one may use the actual maximum fibre count, not necessarily gcd<=T. Since L<=C YZ and R67 gives E<=x^eps H S min(Y,F H S) on the original localized beta when H<=S, the complete selected signed kernel satisfies
 |K_(gcd<=T)| <= x^eps C sqrt(D(1+D/C) H S min(Y,F H S) (C T+YZ)).
In particular this uses the ENTIRE actual beta for the selected gcd condition, not a new array with arbitrarily chosen phases or a claim that all beta have small gcd. The original h and s tuple multiplicities are already included in beta. This is an unconditional source-level bound relative to the original elementary divisor estimate, with no use of the eight-field spectral input.

On the same nominal scales of R209,
 log_x D=.401955995, log_x S=.196084005, log_x C=.598040000, log_x Z=.392168010, H<=S.
Take actual Y<=x^.18 and T=x^.005. Then 1+D/C=O(1), C*T dominates Y*Z in the bound, and min(Y,FHS)<=Y. The exponent of the direct W4 estimate is at most
 .59804 + .401955995/2 + .196084005 + .18/2 + (.59804+.005)/2
 = 1.3866220025.
The original W*=U^2 R^2 S^3=D*^2 S^3 has exponent 1.392164005 on these nominal scales. Hence the strict W4 reserve is .0055420025. After the square-root return the reserve is .00277100125 before the original phase cost 5kappa, normalization allowance sigma/10 and desired E2 sigma/2. On the stated frozen tiny-sigma regime this is sufficient. R209 already paid all gcd on Y<=x^.09; if both results are used, retain R209 on that region and use A02 only on the disjoint additional selected coefficient blocks (or take the better bound on overlapping blocks, never multiply savings). This increases the illustrative direct y range from .09 to .18 ONLY under gcd(abs(y),z)<=x^.005. It is not an estimate for the whole larger y block. The complement with gcd>T remains unpaid by this estimate; no density assertion about the actual coefficients. At nominal largest Y~x^.392, even T=1 leaves YZ dominating and the envelope exceeds W*. Thus the actual dense maximal-scale signed W4 still requires a genuine stronger estimate or the original same-family spectral binding. Neither A10/A14/A19/A21 nor S01-S08 provider binding is newly supplied. No reopening of the accepted diagonal.

## B01 Actual sharp free-interval length retained on the entire physical harmonic shell

Use precisely R209's true one-free rectangle after the R61/R62 actual owner, rough/Brun and Abel separation:
 E=sum_(q in Qset) rho(q) sum_(n in I) a_n sum_(v in J) [1_(c*n*v=N mod q)-1_(gcd(c*n*v,q)=1)/phi(q)].
N any positive even target, c>0 fixed original Brun divisor, n positive <=C X, actual a_n independent of q,k,v. J is the literal positive integer interval; put Jlen=#J (empty J gives zero). Actual gcd(N,q)=1, own-unit mask gcd(cn,q)=1 retained, original physical rho unchanged. Let q~Q be a nonempty actual shell q>=2, with actual count M, actual squared weight mass W_Q=sum|rho(q)|^2, L=#support(a), E_a=sum|a_n|^2. No squarefree assumption or CX<Q assumption. Actual short and free-interval scales satisfy the R61/R62 product and coefficient gates; in particular Jlen<=C B and X B<=C N for the actual free-scale B in those consumers (after fixing c, Jlen can only be smaller up to endpoint constants). Do NOT assume an arbitrary high-conductor PP consumer has this one-free rectangle identity.

For each nonzero centered Fourier integer k, the exact normalized sharp interval coefficient is
 dJ_q(k)=q^-1 sum_(v in J)e(-k*v/q).
It has simultaneous bounds |dJ_q(k)|<=Jlen/q and |dJ_q(k)|<=C/|k|, by the trivial count and geometric sum. For a signed dyadic block H<=|k|<2H, R209's all-shell joint short energy is
 sum_(q,k)|T_q(k)|^2 <= N^eps (M H+Q L)E_a,
with exact clipping and possible further harmonic subsets by positive enlargement. Therefore the SAME Cauchy estimate, retaining the actual sharp interval coefficient, yields
 |E_(Q,H)| <= N^eps sqrt(W_Q E_a) sqrt(M+Q L/H) min(1,H Jlen/Q).
This is valid even if Jlen>Q or if the block is empty. The original zero-frequency correction is still the exact primitive mean, treated separately as in R209; it is not replaced by a uniform residue mean.

Put J_eff=min(Q,Jlen) with harmless absolute shell constants, Q>=1,Jlen>=1. For every H>=1,
 min(1,H Jlen/Q)*sqrt(Q L/H) <= sqrt(L J_eff)
up to absolute constants: if Jlen>=Q use H>=1. Otherwise split H<=Q/Jlen and H>=Q/Jlen; on the first branch the square is L H Jlen^2/Q<=L Jlen, and on the second it is QL/H<=L Jlen. The M term is bounded by sqrt(M) on all blocks. One can simply sum O(log N) signed dyadic blocks; more sharply the two geometric branches give a bounded sum O(sqrt(L J_eff)) for the second term, while the first may cost O(log N). Indeed for Jlen<Q the second term grows as sqrt(H) before H=Q/Jlen and decreases as 1/sqrt(H) afterwards, so both dyadic series are bounded by a constant times their maximum. For Jlen>=Q it decreases from H=1. The shell has at most O(log N) blocks since q polynomially bounded. We obtain a complete nonzero-frequency bound for the ORIGINAL sharp interval:
 |E_(Q,nonzero)| <= N^eps sqrt(W_Q E_a) [sqrt(M) log(2Q)+sqrt(L min(Q,Jlen))].
Any fixed factors from sign and endpoint convention are absorbed. This is not a new distribution estimate for the generic dense case; it is a stricter use of the actual finite Fourier coefficient near the origin. It is a return on the whole shell, not merely a selection of high harmonics.

## B02 Improved sufficient full-shell gate with true product support

The zero-frequency term of the actual primitive error is
 sum_q rho(q) sum_(n:(cn,q)=1)a_n [Jlen/q-#(v in J:(v,q)=1)/phi(q)].
Its absolute envelope remains (sum|a_n|) sum_q |rho(q)| tau(q)/phi(q). By the original totient sum, uniform divisor subpower and the actual E_a<=N^eps X,L<=C X, it is <=N^eps X on all shells together. q=1 contributes identically zero. This bound is harmless on the one-free scale X<=N^.5. No additional assumption on the signed primitive mean is introduced.

Thus a sufficient complete shell gate is
 W_Q E_a [M+L min(Q,Jlen)] <= C N^(2-2eta0)
for fixed eta0>0, with selectable eps small enough to absorb fixed log powers. Unlike R209 it does not insert Q instead of the actual interval length when Jlen<Q. On the original actual product support, L Jlen<=C X B<=C N. In particular at X<=N^.5, Q<=N^.6 and W_Q<=C N^.49, with actual E_a<=N^eps X and M<=C Q,
 W_Q E_a M <= N^(1.59+eps),
 W_Q E_a L min(Q,Jlen) <= N^(1.99+eps).
Consequently the whole nonzero-frequency shell is O(N^(.995+eps)), and the primitive mean is negligible. This strengthens R209's sufficient mass threshold N^.39 to N^.49 on this true product-bounded one-free carrier. With X<=N^alpha the explicit sufficient exponent condition is w+alpha+max(theta,min(alpha+theta,1))<2 for W_Q<=N^w,Q<=N^theta, using L<=C X and Jlen<=C N/X; retain literal lengths for sharper estimates. The actual W_Q may be dense, and no verification of W_Q<=N^.49 on all remaining rows is claimed. On the unrestricted nominal dense W_Q~Q~N^.6,X~N^.5,Jlen~N^.5, the new second term is N^1.05 rather than R209's N^1.1 full-shell bound, still not a strict saving. The high frequency R209 payment and R62 full one-free gate remain alternatives; no multiplication of independent upper bounds on the same shell.

Restore the actual R61/R62 rough-gap residual, original Brun divisor multiplicities, one-free profile/owner exact Abel return with the original stronger log precision. The new gate provides a fixed power reserve only for those actual rectangles and shells satisfying the displayed mass and support conditions. It is NOT a proof of the full raw hTail, mixed/nonclustered consumers, P01/P13/P57/P62 coverage or new Full87 rank. The generic dense low/middle-frequency carrier still requires an actual signed estimate or a verified different original consumer.

## Status

A01-A02: joint original W4 rational-fibre completion; strict local payment on small-gcd medium-y sector with nominal reserve .0055420025. General large-y and large-gcd complements remain. B01-B02: retain literal interval length, sum the dyadic high/low coefficient bounds and obtain stronger complete weighted shell gate, nominal mass exponent .49 on true product support. No actual coverage assertion. No new same-family spectral supplier, no dense W4 or dense physical low-middle estimate, no full F041/F043 or high-rank closure. No new external theorem or axiom, Lean edit, compile, kernel replay or acceptance. construction_ready=false. A/C/G19 untouched.
