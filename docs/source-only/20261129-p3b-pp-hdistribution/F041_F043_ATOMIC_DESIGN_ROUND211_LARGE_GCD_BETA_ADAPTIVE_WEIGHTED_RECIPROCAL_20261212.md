# R211 — localized large-gcd beta energy and adaptive weighted reciprocal/harmonic dispatch

Baseline 44672b2ae1697ebedc85b619385789cd70f487fb (R210), branch compare identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. Read R60 reciprocal Parseval completion, R67 localized original multiplicity, R209/R210 direct W4 and weighted sharp-interval bounds. No new external theorem, axiom, Lean edit, compile or acceptance. New results are local source-level inequalities; neither generic dense target is established.

## A01 Actual localized beta norm on the large gcd coefficient sector

Retain original beta(y,z) of ana:beta-definition, z=s1*s2, y=f*(h1*s1-h2*s2)!=0, positive s_i~S, nonzero signed f~F (fix sign), 0<|h_i|<=H, actual bounded weights and original masks. H<=S on the original indicated medium geometry; all scales polynomial in x. Select entire actual coefficient pairs with |y|<=C Y and gcd(abs(y),z)>=T, T>=1. Let E_large be their sum of |beta|². This selection is independent of b,c and is made BEFORE W4 signed kernel estimation.

At fixed nonzero y,z the number of possible s1,s2,f is <=tau(z)*tau(abs(y))=x^o(1). Write k=y/f!=0; for each fixed s1,s2,k let A(s1,s2,k) count original signed h pairs h1*s1-h2*s2=k. Finite Cauchy on these decompositions bounds |beta(y,z)|² by x^eps times the sum of A(s1,s2,k)² over these choices. Retain the exact y,z selection.

Fix y and one actual f dividing y. Set g=gcd(s1,s2); then g|k, so there are at most x^eps possible g (nonzero k, no divisor count at zero). Write s1=g*u,s2=g*v, gcd(u,v)=1, u,v~S/g. Let d0=gcd(abs(y),z)>=T; d0|abs(y), hence x^eps choices. Put d'=d0/gcd(d0,g²). Because d0|g²*u*v, we have d'|u*v. By coprimality of u,v, split d'=d1*d2 with d1|u,d2|v; at most x^eps choices. All these are genuine selections of the actual integer carrier, not assumptions on the coefficients.

For fixed y,f,g,d0,d1,d2, count the original h,u,v solutions h1*u-h2*v=k/g. Choose h1 and u divisible by d1: O(H S/(g*d1)) choices by nonzero positive multiple counting from zero, without an additive unit term. Then h2*v=h1*u-k/g is nonzero on the actual carrier, so at most x^eps signed h2,positive v factorizations; the d2 condition and support can only reduce this count. Conversely choose h2 and v divisible by d2 and factor the nonzero h1*u. Take the better of the two estimates; since max(d1,d2)>=sqrt(d'), the first-moment tuple count is <=x^eps H S/(g sqrt(d')). For a fixed first tuple and its s1,s2,k, the second h pair in A² differs by (j*v,j*u) with integer j, by coprimality. There are <=C(1+H g/S) possibilities, including j=0. Thus the required squared-count bound for these fixed data is
 x^eps (H S/(g sqrt(d')))*(1+H g/S)
 <= x^eps [H S/sqrt(d0)+H²].
The inequality uses g sqrt(d')>=sqrt(d0), and d'>=1. Sum the actual divisor choices f,g,d0,d1,d2 at selectable subpower cost (uniform for every nonzero y); sum O(Y) nonzero y. This proves the genuine localized bound
 E_large <= x^eps H S Y (T^(-1/2)+H/S).
No small-g or coprime-s assumption. The H/S term is essential in this derivation: it pays potentially numerous h-collisions for very large g. On actual nonempty polynomial blocks, it is strictly small by the original H/S budget, but need not have a large fixed exponent independent of sigma. The bound is not multiplied by R67's general localized estimate; take the smaller valid envelope. For T>max possible gcd the selected array is empty. Arbitrary further (y,z)-dependent deletions only reduce the energy. No claim of improvement of the unrestricted maximal-scale beta norm.

## A02 Pay complementary gcd sectors of an actual intermediate-y block under explicit H/S gate

Apply R209's complete b energy to this selected beta array:
 |K_large| <= x^eps C sqrt(D Y (1+D/C)(C+Z)) sqrt(E_large)
 <= x^eps C Y sqrt(D(1+D/C)(C+Z) H S) sqrt(T^(-1/2)+H/S).
This is a bound on the ORIGINAL signed W4 nonzero contribution with gcd(abs(y),z)>=T, not a conditional bound on a different character moment. Apply R210's joint rational-fibre bound to the disjoint complement gcd(abs(y),z)<T:
 |K_small| <= x^eps C sqrt(D(1+D/C) H S min(Y,FHS) (C T+YZ)).
Thus if both bounds have the required strict reserve relative to W*=U²R²S³, the entire actual y-block is paid without any remaining gcd restriction. No product of separate estimates and no assumed relative occupancy.

Illustration on R209/R210 nominal D=x^.401955995, S=x^.196084005, C=x^.598040000, Z=x^.392168010, W*=x^1.392164005. Add the explicit internal condition H/S<=x^(-.0025), not a statement that all actual frozen medium blocks meet this stronger margin. Choose Y<=x^.10 and T=x^.006. For the large-gcd envelope, the R209 exponent with H<=S is .59804+.401955995/2+.59804/2+.196084005+.10=1.3941220025. The actual H/S improves the square-root HS factor by .00125, and T^(-1/2)+H/S=O(x^(-.0025)) improves the extra square-root factor by .00125. Hence exponent <=1.3916220025, strict W4 reserve .0005420025. For the small-gcd envelope, using even H<=S, max(.59804+.006,.10+.392168010)=.60404; the exponent is <=.59804+.401955995/2+.196084005+.10/2+.60404/2=1.3471220025, safely below W*. (Using the actual smaller H only improves it.) The whole intermediate block is thus paid at this explicit scale/H gate. Compared with R209 under the SAME H gate, its bound at Y=x^.10 has exponent 1.3928720025, so the new large-gcd energy is a genuine strict improvement there. The square-root return still has .00027100125 reserve, sufficient against the fixed original tiny-sigma phase and normalization losses when selectable eps is small. Do not extend this numerical example to blocks with only the original weaker H/S power margin without checking the literal inequalities. Largest Y~x^.392 remains far outside the new direct envelopes. The original S01--S08 same-family spectral root and signed maximal-scale W4 are still unbound. No new oldspace supplier or diagonal work.

## B01 Hybrid low-frequency reciprocal bound with actual rho squared mass

Use the exact R61/R62/R208-R210 one-free rectangle with literal physical weight rho:
 E=sum_(q in Qset) rho(q) sum_(n in I) a_n sum_(v in J) [1_(c*n*v=N mod q)-1_(gcd(c*n*v,q)=1)/phi(q)].
N arbitrary even, c fixed actual Brun divisor with c=N^o(1), n in actual dyadic short interval [X,C X] (X>=1), J positive integer interval, actual q-independent a_n with |a_n|<=N^o(1) uniformly from the original divisor-bounded occurrence profile, E_a<=N^o(1) X, L=#support<=C X. Original rough-gap, owner, free role, exact rectangle and Abel gates remain mandatory. Original gcd(N,q)=1 and own-unit gcd(c*n,q)=1 retained. On actual dyadic modulus shell q~Q, Q<=N^.6, define W_Q=sum_actual |rho(q)|², M=#actual q<=C Q. The primitive zero mean is paid separately as in R209/R210; q=1 zero.

For fixed signed nonzero centered harmonic k in a block H<=|k|<2H, T_q(k)=sum_(n:(cn,q)=1)a_n e(kN inv(cn)/q). The exact sharp interval coefficient is bounded by C/H. Cauchy over the ACTUAL weighted q sum gives
 |sum_actual rho(q)dJ_q(k) T_q(k)| <= C sqrt(W_Q)/H * sqrt(sum_(q~Q full interval)|T_q(k)|²).
Enlarge only this nonnegative norm square to the full dyadic q interval after removing bounded weights and the actual centered clipping. For the enlarged q square the phase is defined whenever (cn,q)=1, even if (N,q)>1; R60 reciprocal proof needs only the former unit condition and works for all N. Do not introduce a gcd(N,q)=1 mask into the signed pair completion on the enlarged interval.

Use the previously derived R60 reciprocal completion with the original registered complete Kloosterman Weil input. For distinct n,n' write g=gcd(n,n'), n=g*u,n'=g*v, gcd(u,v)=1, modulus Lpair=lcm(cn,cn')=c*g*u*v, Cpair=N*k*(v-u). Exact reciprocity gives pair phase e(-Cpair inv(q)/Lpair+Cpair/(Lpair*q)) on (q,Lpair)=1. R60 bounds its full interval sum by
 N^eps [Q*gcd(Lpair,abs(Cpair))/Lpair + sqrt(Lpair)+sqrt((Lpair+Q)*abs(Cpair)/(Lpair*Q))]
with an extra harmless baseline sqrt(Lpair+Q) allowed. Its exact zero-term aggregate over the short interval is <=N^eps Q X, by the R60 gcd(a,N|k|)/a^(3/2) summation. The diagonal is <=Q E_a. Since n,n'~X, Lpair<=C c X² and abs(Cpair)/Lpair=N|k|*abs(1/(cn)-1/(cn'))<=C N|k|/(c X). Thus after multiplying the true bounded short coefficient products and summing all pairs, the full positive moment is bounded by
 sum_(q~Q full)|T_q(k)|² <= N^eps [Q X + X² sqrt((X²+Q)*(1+N|k|/(X Q)))].
Here c=N^o(1) is absorbed in eps, and all original actual profile constants are fixed before N. This is exactly the R60/R61 completion, not a new external theorem; the new return retains the actual W_Q instead of substituting Q. It needs the dyadic lower short endpoint comparable to X, unlike the R209 joint harmonic moment that also handles general support [1,CX].

For |k|~H, sum O(H) k after the fixed-k Cauchy bound, obtaining
 |E_(Q,H)| <= N^eps sqrt(W_Q) [sqrt(Q X)+X (X²+Q)^(1/4)(1+NH/(X Q))^(1/4)].
The extra exact interval factor min(1,H Jlen/Q) from R210 can also be inserted, but is not needed for the following new gate. Neither a bound on the signed q sum with arbitrary weights nor a complete q interval assumption on rho is used: the arbitrary actual rho enters only the first Cauchy square. This is a valid low/middle-frequency estimate for the original physical shell, using only the original licensed Weil completion.

## B02 Adaptive dense-weight threshold .54 for X<=N^.48: all frequencies

For high harmonics use the independent R209 actual weighted joint harmonic bound, dropping the optional interval length factor:
 |E_(Q,H)| <= N^eps sqrt(W_Q E_a) sqrt(M+Q L/H)
 <= N^eps [sqrt(W_Q X Q)+sqrt(W_Q)*X*sqrt(Q/H)].
Use these as two alternative estimates on disjoint frequency blocks, not multiply their savings. For lower modulus shells use R210's entire sharp interval estimate, including the actual product support X*Jlen<=C N.

Assume the actual sufficient local conditions X<=C N^.48, W_Q<=C N^.54 on each selected shell, Q<=C N^.6. There is no asserted global property of the frozen rho. Write alpha=log_N X<=.48+o(1), theta=log_N Q<=.6+o(1), W_Q<=C N^w with w<=min(theta,.54)+o(1). Ignore fixed constants in the exponents, retaining strict margins. Empty shells and zero arrays are trivial.
- theta<=.51: R210 whole-frequency bound sqrt(W_Q E_a)*[sqrt(M)log(2Q)+sqrt(L min(Q,Jlen))]. Since L Jlen<=C N and W_Q<=C Q, exponents <=(.51+.48+.51)/2=.75 and (.51+.48+1)/2=.995 respectively. This pays all frequencies on these actual small shells, even if their weights are dense.
- .51<theta<=.6: choose an internal adaptive dyadic splitting threshold H0=Q*N^(-.49) (round to a dyadic scale, factor two harmless). It is >=N^.02 up to fixed constants. For H<=H0 use B01. The first term exponent <=(w+theta+alpha)/2<=.81. The second exponent is at most
 w/2+alpha+max(2alpha,theta)/4+max(0,.51-alpha)/4.
Indeed NH/(XQ)<=C N^.51/X. This expression is nondecreasing in alpha (last max can decrease by at most one quarter of an increase, while alpha increases directly), and nondecreasing in theta and w. At alpha=.48,theta=.6,w=.54 its value is .27+.48+.24+.0075=.9975. Hence every lower block is power-small.
- H>H0 on these same shells: R209's high harmonic bound has first term <=N^.81, and second term <=N^(.27+.48+.49/2+o(1))=N^(.995+o(1)), since Q/H<=C N^.49.

Summing the O(log N) true signed frequency blocks and O(log N) dyadic modulus shells leaves O(N^(.9975+o(1))) with fixed reserve .0025. The exact primitive mean contributes at most N^(.48+o(1)) by R209/R210's original totient sum and divisor coefficient bound; q=1 identically zero. Restore original one-free rough-gap residual (with chosen stronger log precision), original Brun divisor multiplicities N^o(1), role profile/Abel return, and actual owner identity on the verified rectangle: the strict power margin gives every fixed requested log saving. This is a full local physical-shell dispatch for the actual original rectangle when the weight gate holds. R210 at alpha=.48 only guarantees the product-based condition w+alpha+1<2, i.e. w<.52, so w=.54 is a genuine new sufficient region. It uses original reciprocal Weil on the low side, not just the elementary moment. R62's unweighted full one-free X<7/15 gate remains an alternative; the present conditional weighted region does not establish a wider dense-weight full one-free range.

In particular at dense W_Q~Q~N^.6,X~N^.48 the high/low estimates still leave a gap, and at X~N^.5 the available estimates do not close the general full shell. No assumed sparsity of original rho or actual row census, no claim all P01/P13/P57/P62 or Full87 high raw remainders satisfy the new gate. No change of cap, physical rho, original coefficient, or hTail.

## Status

A01 proves actual localized large-gcd beta energy including the nonzero h-collision allowance; A02 gives a full local intermediate-y block payment at a stronger explicit H/S gate, via disjoint small/large gcd selections. Dense maximal-y W4 and original same-family spectral bindings remain OPEN. B01-B02 combine original reciprocal completion with literal physical weight mass and adaptive high-harmonic dispatch to obtain a complete sufficient weighted shell gate X<=N^.48,W_Q<=N^.54 with fixed .0025 reserve, retaining true one-free rectangle prerequisites. General dense weights and exhaustive actual consumer coverage remain OPEN. No new external theorem/axiom, production Lean edits, compilation, kernel replay, new complete rank or formula acceptance. construction_ready=false. A/C/G19 unchanged.
