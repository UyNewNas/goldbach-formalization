# R315 — joint selected-pair pruning and determinant restriction in one retained bandlimited variance
Baseline R314 8459cf1d94f77643d6cb00b172bed6198e7b9ea3. DESIGN ONLY. Frozen 1106 S1/S2, original eight ClassicalInputs, actual HB alpha/beta, signed Full87 W/rho/keep/tag, owner, hTail and physical gates unchanged. No new external input, production edits, Lean/kernel or complete formula credit.

## A01 F041 boundary
No new actual same-family spectral supplier established this round. Preserve R309 literal geometry and R310–314 exact ClassicalInputs consumer, including the same M,H,E and fixed delta, constants before chart variables. No new F041 source acceptance or estimate. No reproof of already paid geometry/diagonal ancestors or additional spectral hypothesis. F041 OPEN. Mathematical work this round is on F043.

## B01 Original retained polynomial and important distinction between two representations
Re-read R314 1fbab2ebe3d99f0b254b995eb3be9ef69e6b7a79, actual selected profile f95e5de6e952e121bd1eb377fd9a5cf06a7c2a9c, highRank 2af57f41485cc0262a89fe83bbaa3edd190e44e5. Retain R313–314 beta-Cauchy route: original f squarefree coprime N, H*<f<=Q<=N^.6, D<f<=2D, actual signed w_f=W_eff(f), |w_f|<=log^C N. U,V>=N^a, UV<=CN, U<=N^.335. alpha0 is original alpha with gcd(u,N)=1; support u>1 and rough p|u implies p>Y=N^(c/(loglog N)^3) for fixed c>0. Original betaEnergy<=V log^C N. R312–313 already pay original signed sum's noncoprime-N terms and uv=N; never assert original auxiliary SW on alpha0. On this support uv!=N for EVERY integer v. R314 pays all ell>L, L=log^B N, in weighted L2, and the whole gcd(f,g)>H sector, H=log^B' N, in retained polynomial. R313 pays small determinant |j|<=J0=floor(U/log^K N) with adjustable K. The physical u,u' pruning R307 does not automatically survive a frequency determinant restriction; one must pay its INTERSECTION with small determinants in the retained polynomial. The new result is exactly that joint payment.

## B02 Uniform retained Fourier energy for every restricted/twisted selected row
For any sequence c(u) supported on an arbitrary subset S of the actual selected prefix, |c(u)|<=1, define
 Z[c]_(f,a)=(w_f/f) sum_(ell|f,ell<=L) 1/phi(ell) sum_(u in S,(u,f)=1) c(u) e(-a r_(f,ell,u)/f),
 a primitive mod f, r=N inverse(u) mod h=f/ell, r=0 mod ell.
 All f, a, ell and w_f are the original R314 retained data; no change to physical cuts. For each ell<=L, h=f/ell>U eventually since D>=sqrt(N)/log^C N and U<=N^.335. Thus distinct u in [1,U] have distinct residues mod h; for units, inversion and multiplication by N inverse(ell) permute those residues. Orthogonality on all a mod f, with primitive restriction only decreasing the square energy, gives
 sum_(a primitive f)|Z[c]_(f,a;ell)|² <= |w_f|² |S|/[f phi(ell)²].
 This is valid for c with any phases, not just alpha0. By weighted Cauchy across ell, use sum_(ell|f)1/ell<=1+log Q and sum_(ell|f)ell/phi(ell)²<=log^C N since ell/phi(ell)<=log² N and sum 1/ell harmonic. Then sum over f in band, sum 1/f<=C, yields
 E[c]=sum_(f,a)|Z[c]_(f,a)|² <= C |S| log^C N.
 Constants uniform S, phases and actual atom; no pointwise N^epsilon costs and no SW for modified sequences.

## B03 Small-determinant bilinear operator on arbitrary selected sequences
On original retained frequencies (f,a) define matrix M by
 M_(f,a;g,b) = G_V(a/f-b/g) 1_(gcd(f,g)<=H) 1_(|j|<=J0),
 j=ag-bf-rfg, r nearest integer to a/f-b/g when G_V nonzero. G_V is original R313 triangular weight, bounded by C V, vanishes unless |j|<fg/(2V); tie irrelevant. Matrix symmetric real nonnegative entries, and for each fixed row and integer j there is at most one g in band D<g<=2D by a g=j mod f, then unique b mod g. Therefore row and column absolute sums <=C V(1+J0), independent of actual signs. By Cauchy on the matrix with absolute entries (or Schur bound), for two arbitrary coefficient vectors,
 |sum M_(i,k) x_i conj(y_k)| <= C V(1+J0)||x||_2||y||_2.
 In particular B02 implies
 |B_M(c,d)|<= C V(1+J0) sqrt(|supp c| |supp d|) log^C N.
 This remains true for independent unit phases on c,d and for all restrictions of conductor pair matrix to symmetric subsets depending only on f,g. It is not the same as imposing a general u,u' graph by positivity; the next steps give the required factorization.

## B04 Exact Möbius and finite Fourier factorization of the bad selected graph
Fix M0=floor(U/log^B0 N) (>=1 eventually), and define bad graph P on actual selected u,u' by gcd(u,u')>1 OR |u-u'|<=M0. Include equality in close graph. Define C(u,u')=1_(gcd(u,u')>1), A(u,u')=1_(|u-u'|<=M0).
 Exact identity C = -sum_(2<=d<=U) mu(d) 1_(d|u)1_(d|u') by divisor Mobius inversion. Consequently for ANY common twist of alpha0 by a phase, the small-determinant C-graph contribution is bounded by sum_d |B_M(alpha0 1_(d|u), alpha0 1_(d|u))| <= C V(1+J0) U log^C N, since |supp|<=floor(U/d), sum 1/d<=log U. No loss depending on the number of prime factors, no assumption that graph restriction is PSD.
 For A, take integer period P0=2 ceil(U)+1, so actual difference in [-U,U] has a unique representative in that range. Finite DFT of interval [-M0,M0] gives exact
 A(u,u')=sum_(r mod P0) c_r e(r(u-u')/P0),
 c_r=(1/P0) sum_(|k|<=M0)e(-rk/P0).
 Bound |c_r|<=min((2M0+1)/P0, C/min(r,P0-r)) for r!=0 via geometric series, c_0<=1, hence sum |c_r|<=C log(2U). Twisting alpha0 by e(ru/P0) preserves support and magnitude. A-graph contribution bounded via B03 for these same twists, at cost C V(1+J0) U log^C N. Intersection AC has exact product of the two decompositions: use both twist and divisibility restriction, total cost still C V(1+J0) U log^C N. Thus union P=A+C-AC has the SAME bound. In particular after restoring betaEnergy:
 betaEnergy * |T_(small j, small gcd, bad selected graph)| <= C N² log^C N (1+J0)/U.
 Choose K large AFTER fixed log losses and requested precision, before all actual rows. This is the missing overlap bound; it works for actual retained cofactor polynomial, not just ell=1. No new spectral or distribution input.

## B05 Full bandlimited physical payment of the same graph
From R314 B03 M_1^L(u,v)<=log^C N tau(|uv-N|), on actual alpha0 support for any v (at v=0 use sharper prior bound). For v!=0 and |v|<=TV, T>=1, original shifted moments give sum_(u,u',v) [tau(|uv-N|)tau(|u'v-N|)]²<=C U N T log^C(2NT), as in R314 by product multiplicity <=tau(|uv|) and fixed divisor moments. For any graph with |P| pairs, count triples <=C |P| VT. Cauchy and restoring betaEnergy yields <=C N² T log^C(2NT) sqrt(|P|/U²), since UV<=CN. Weighted dyadic shells with psi decay O(T^-2) sum to fixed log power. At v=0 all pair contributions paid absolutely at cost C NU log^C N by R314; this also bounds any subset. Because original alpha0 is rough, noncoprime u,u' imply some p>Y divides both, so |C graph|<=U² sum_(p>Y)1/p²<=C U²/Y. Close graph size <=U(2M0+1)<=C U²/log^B0 N for large N. Therefore
 betaEnergy * |T_(all j, small gcd, bad selected graph)| <= C N² log^C N [Y^-1/2 + log^(-B0/2) N + U/N].
 This proof extends R307's absolute sparse-pair bound to the SAME retained infinite weighted Ramanujan polynomial; no use of roughness of auxiliary v, no application of original finite-N moment to unbounded v without dyadic shell rescaling. Holds for any conductor pair subset depending only on f,g by absolute majorization. Choose B0 large to pay desired precision.

## B06 Legally combine both cuts in exact finite frequency expansion
In retained T_psi, first remove gcd(f,g)>H by R314, then partition on small j and bad selected graph. Both expansions finite in f,g,a,b,u,u',ell,ell'; the infinite v sum was already evaluated by G_V, so restrictions can be expressed on same finite terms. Algebraically
 T_(small gcd, large j, good selected graph)
 =T_(small gcd, all j, all pairs)-T_(small gcd, small j, all pairs)
 -T_(small gcd, all j, bad pairs)+T_(small gcd, small j, bad pairs).
 First removed small-j term paid by R313 with R314 retained energy. Second removed graph paid by B05; overlap paid by B04. No positivity claim for any separate signed sector, exact inclusion-exclusion identity. Thus sufficient to bound remaining REAL sum (symmetry) with simultaneous constraints:
 f,g original retained band, gcd(f,g)<=H; ell|f,ell'|g <=L;
 J0<|ag-bf-rfg|<fg/(2V);
 gcd(u,u')=1, |u-u'|>M0; gcd(uu',N)=1;
 (u,f)=(u',g)=1 as own unit masks.
 Original w_f conj(w_g), alpha0(u) conj(alpha0(u'), inverse phases and G_V all retained. Cross conditions gcd(u,g)=gcd(u',f)=1 have NOT been imposed: R311 cross pruning would require its own overlap proof for the frequency graph, which is conductor-dependent. Nor is full shifted gcd pruning from R312 applied after frequency cut. Exact R314 common fibre elimination still works because u,u' restrictions independent of a,b,t. In pure s=1, ell=ell'=1, phases remain e(-Nj inverse(gu)/f - Nj inverse(fu')/g), both inverses legitimate under own masks and gcd(f,g)=1. No claim this incomplete sum cancels or that complete Weil alone applies. Next seek estimate exploiting these actual coprime, separated selected variables and inverse phase, not repeat graph/tail reductions. Original direct signed target remains alternative. No proof of full F043.

## Terminal
F041 no new actual spectral supplier, OPEN. F043 new uniform energy for arbitrary restricted/twisted actual selected row, exact small-determinant overlap payment via Mobius and DFT, full physical graph payment and rigorous joint pruning in the same retained bandlimited variance. Remaining actual inverse-phase cancellation OPEN. No new external input, production edits, Lean/kernel or complete formula credit. construction_ready=false.