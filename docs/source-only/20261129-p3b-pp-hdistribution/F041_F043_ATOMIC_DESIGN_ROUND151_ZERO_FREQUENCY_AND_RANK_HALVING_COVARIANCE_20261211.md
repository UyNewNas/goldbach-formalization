# R151 — zero-frequency common-slot payment and exact low-rank covariance reduction
Baseline 09c26e15b902873b76b126ac13928b0c1fea3471 (R150). DESIGN ONLY. Frozen 1106, rho, S1/S2, hTail, four NumericGates and eight ClassicalInputs unchanged. No new external theorem/axiom or Lean edits.

## A01 Pay common-prime zero-frequency projections on the actual rectangle
Retain R150 A02, ell=s*s' squarefree with distinct primes s,s', gcd(b,ell)=1, b~D, k in 0<|k|<=C K, y in an interval of length O(Y). For a prime p|ell define H_p={p|k,p|y}. For each b the registered ordinary Weil bound gives
|L_{b ell}(k,y)|^2 <= x^eps gcd(k,y,b ell).
On H_p this gcd is at most p*gcd(k,b ell/p). Bound gcd(k,b ell/p) by sum_{t|b ell/p,t|k}t. Since gcd(p,t)=1 and k nonzero, the number of k divisible by pt is O(K/(pt)) without +1; y multiples of p number O(Y/p+1). Hence
sum_{H_p}|L_{b ell}|^2 <= x^eps K(Y/p+1).
For a block B of at most O(Delta) b values, with |lambda_b(k,y)|<=1 (including arbitrary masks and R150 actual unit real phases), Cauchy in b yields
sum_{H_p}|sum_b lambda_b(k,y)L_{b ell}|^2 <= x^eps Delta^2 K(Y/p+1).
For Y>=p, the square-energy relative to Delta^2 KY is O(x^eps/p). The union H_s U H_s' is paid by summing both bounds. This also bounds off-diagonal contributions on this union by absolute Cauchy (sum_{b,b'} |lambda_b L_b lambda_b' L_b'| <= #B sum_b |L_b|^2). No arbitrary b-dependent mask is removed from the complement.
For the pair graph of R149 A03, CRT local Fourier multiplicity at p has total (p-1)^2 over p^2 frequency pairs. After the local normalization 1/p, its constant frequency-density component Fourier transforms exactly to (p-1)^2/p times 1_{H_p}, the actual local pair value there. Thus subtracting the constant density at each prime in the pair graph is EXACTLY restriction to H_s^c intersect H_s'^c in physical variables. Product expansion is justified by CRT. The previously established energy bound pays the removed part on the actual rectangle, including R150 real twists; no cancellation is claimed merely from removing a mean.
At the nominal slots, Y>>s,s' and the paid energy has power savings min(log_x s,log_x s') (amplitude gain half), on this restricted contribution only. The remaining centered graph still requires a signed joint estimate with savings beating the .185815995--.205815995 energy deficit of R150; the nonzero physical modes and cross-b-dependent phases remain. This is NOT a saving on the whole graph, and does not close W4/G3 or A10/A14/A19/A21.

## B01 Exact rank-halving with original extension weights
Use the actual R149/R150 cluster N=2^D0>4, P_N, rank k0=32768, v_N(m) in [0,2], support m<=CN, and g_p(m)=1_{p|m-N}-1/p. For rank r in [27409,32768] let a=floor(r/2), b=r-a, c=k0-r. For a subset U of primes write G_j(U;m)=sum_{S subset U,|S|=j} prod_{p in S}g_p(m), and e_j(U)=sum_{S subset U,|S|=j} prod_{p in S}1/p, with e_0=1. The literal weighted rank term is
E_r=sum_m v_N(m) sum_{|S|=r} prod_{p in S}g_p(m) * e_c(P_N minus S).
Independently color every prime with one of three colors, with classes U,V,W. Each disjoint triple of subsets A,B,C of sizes a,b,c has probability 3^{-k0} of lying in its specified class. For each original pair (S,C) there are binom(r,a) splits of S. Therefore the exact identity is
E_r = (3^{k0}/binom(r,a)) E_color [ e_c(W) sum_m v_N(m) G_a(U;m) G_b(V;m) ].
This retains EVERY extension prime, not a replacement by an asymptotic constant, and uses no statistical independence of arithmetic errors. a,b<=16384<27409. Constants depend on fixed k0, not N. Applies only to the specified complete cluster and whole conductor coefficients.

## B02 Uniform-in-color unweighted mixed moment and separate second moments
Take an integer interval I of length L~N containing the support of v_N. For fixed disjoint S,T, the product of g_p is periodic modulo product p. Its complete mean is zero. Expand each g_p as indicator minus 1/p; the count of multiples in I differs from L/d by at most one. Thus the unweighted mixed sum over I of each disjoint product is O(2^{a+b}), uniform in colors, and
|sum_{m in I}G_a(U;m)G_b(V;m)| <= C N^{r u1} <= C N^.5978.
For the second moment of G_j, expand pairs S,T of rank j, now possibly overlapping. Local g_p^2=(1-2/p)1_{p|m-N}+1/p^2. The same counting error is O(2^{2j}) for each pair, including n=0. The complete mean vanishes unless S=T, in which case it is prod_{p in S}(p-1)/p^2 <= prod 1/p. Thus
sum_I |G_j|^2 <= L e_j(P_N) + C N^{2j u1} <= C N
for j=a,b, since 2j<=32768 and sum_{p in P_N}1/p=O(1) (R133).
With T0=sum v_N and w_N(m)=v_N(m)-T0/L on I, the uniform baseline contribution to the mixed moment is O(N^.5978). This proves that the remaining rank term is the literal prime-pair-vs-uniform mixed covariance up to power-small error. Cauchy with |w_N|=O(1) gives only O(N), not an all-log saving.

## B03 Exact weighted covariance and irreducible missing input for this route
R149 B03/R142 low-rank absolute primitive shell payment applies to bounded color-supported conductor coefficients, so sum_m v_N G_a and sum_m v_N G_b are O_A(N/log^A N) uniformly in colors. The g_p-to-character error bound is the same telescoping argument of R149; no m=N on this actual support. In particular sum_p |g_p(m)| <= C for m in the support (at most O(1) hits and bounded reciprocal mass), hence |G_j|<=C_j there. If T0>0 define centered G_j^v=G_j-(sum v_N G_j)/T0. Then
sum v_N G_a G_b = sum v_N G_a^v G_b^v + (sum v_N G_a)(sum v_N G_b)/T0.
The last term is O_A(N/log^A N) even without a lower bound on T0, by the uniform pointwise bound for one factor. T0=0 is trivial. Since e_c(W) is bounded, it follows that E_r equals the exact color-averaged centered covariance times 3^{k0}/binom(r,a), up to all-log error. It suffices to prove the signed weighted color-averaged covariance O_A(N/log^A N) for each r; uniform pointwise-in-color bounds are stronger than necessary. No mean-independence assertion is permitted; orthogonality for the uniform integer measure is not orthogonality for v_N. The separate low-rank mean and second-moment estimates do not prove the joint covariance. This reduction uses low-rank factors at the SAME actual m and target N, not the auxiliary-target average nor the R150 two-m coprime square. No new rank is claimed paid.
## Status
New restricted zero-frequency payment and exact rank-halving covariance reduction, with unweighted baseline, separate second moments and weighted mean terms paid. F041 centered signed joint graph and full consumers remain OPEN; F043 actual covariance and all original nonclustered/consumer coverage remain OPEN. construction_ready=false. No Lean edits, builds, independent kernel replay or accepted formula.
