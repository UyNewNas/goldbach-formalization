# R270 — actual normalized map verification, periodized Green test, and low-conductor completion payment

Baseline R269 cc059cf56d3077402e34fce4bb6c7821c9a04969; branch compared identical. Design only. Read actual tree at baseline (9809 entries, not truncated), source-only Part3NormalizedCuspHighTailMeasure f248bf003a27a0b4f1f56374511543eb5aa5ee10, Part3Gamma0GeneralCuspUnitPeriod b910a5450d116e608e70eba9fe7cbd8a3a186cb1, Part3Gamma0QuotientCellPushforward b4dd9676b09aaf4b9d7b68bf20a6f05014ba036f, Part3Gamma0QuotientConullTransport c15d39a8032b27b642057267d449dd3e2b092894, Part3Gamma0ComplexL1PoincareUnfolding 9ca34be8aa494b862fa428bd454433075c916ef6. Preserve original 1106, actual rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. No new external analytic input, production edit, compile or acceptance.

## A01 Actual normalized map verified, not an abstract coordinate assumption

The actual source path is docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen, not the production ImbalancedChen directory. normalizedCuspQuotientMap N hN g z = orbitProjection N (frameAction N hN g z). frameAction N hN g z = normalizedScaling N hN g • z, with normalizedScaling : SL(2,R) = integralReal gamma * widthDiagonal (cuspWidth N gamma) (...). normalizedScaling_entries explicitly gives the sqrt(width) factors. frameAction_measurableEmbedding and frameAction_restrict_measurePreserving are already in this source. Thus R269's mathematical global invertible orientation-preserving isometry premise is verified for the actual definition, for either originalFrame, no need to assume the identity chart. Inverse is the inverse SL(2,R) action. Existing hu/hPDE cover all upperDomain, hence R269 covariance proves global C2 and eigen-PDE for U composed with orbitProjection mathematically. Lean chain-rule/positive-chart covariance and chartPullback identification remain to implement and check. Do not claim source-only files compiled solely because their definitions are present.

## A02 Compact quotient Green integration via one periodized compact bump

Reuse actual complex_poincare_unfolding: for integrable complex seed F on H,
 integral_Y complexPoincare N F d(carrierPushforward N)=integral_H F d(volume).
The actual reducedProjection_map_measure and complexPoincare_projection show this is the actual quotient normalization and the effective-group trace on a conull carrier, not a new measure. R268 cutoff chi_R exists mathematically with quotient support D<=2R+1.

For an invariant C2 u and invariant C1 test v with compact quotient support within D<=A, choose smooth compact beta>=0 on H, beta=1 on closed ball B(x0,A+2), supported in larger ball. P beta(x)=sum_(gamma effective) beta(gamma x), smooth invariant by locally finite translates. On D<=A+1, at least one orbit representative lies in that ball, so P beta>=1. Choose smooth real psi on [0,infty) with psi(t)=1/t for t>=1, bounded smooth near zero. Put p(x)=beta(x)*psi(P beta(x)). This is smooth compact supported, and Pp=1 on a neighborhood of test support, with d(Pp)=0 there. Proper discontinuity/local finiteness needed: for compact K,L in H, only finitely many integral matrices send K to meet L modulo sign. Elementary proof: uniform positive lower/upper heights and real part bounds imply |cz+d|²=y/Im(gamma z) bounded, hence integer c,d bounded; apply same to inverse to bound a, then |az+b|=|gamma z||cz+d| bounds b. Thus finite, and periodized derivatives are legitimate locally. No quotient chart partition or stabilizer division necessary because existing effective-group unfolding supplies actual normalization.

Apply ordinary compact-support Euclidean Green in H to p*conjugate(v) (hyperbolic area y^-2 dxdy cancels positive Laplacian -y² Delta_E):
 integral_H p(Delta u) conjugate(v)
 = integral_H p grad u . grad conjugate(v) + integral_H conjugate(v) grad u . grad p.
All seeds compactly supported and integrable. Unfold first two terms via actual complex_poincare_unfolding. Their periodizations are the corresponding invariant functions on the conull carrier because Pp=1 on support. For last term, isometry covariance of gradient gives periodization = conjugate(v) grad u . grad(Pp)=0 everywhere on H; hence its integral vanishes by same unfolding. This proves weak Green with actual carrierPushforward mathematically. Applies to v=chi_R² u and to chi_R times other eigenrepresentatives, no global gradient integrability needed at the start. Then R267 Caccioppoli/Fatou and cutoff Green prove orthogonality for distinct eigenvalues. R266 projection transport applies when both complete bases are on the same actual allFrameCuspSubspace. Existing conull source avoids pointwise claims about arbitrary L2 representatives.

Remaining binding: smooth radial cutoff and bump, finite local translated derivatives, chart C2 covariance, Euclidean compact-support Green with complex components, source complex unfolding imports and exact gradient covariance. No new assumption in ClassicalInputs; no proof of external spectral existence, completeness, same normalization, nonzero probe candidate or all eight source terms here. This is a narrower internal Green implementation path, not F041 closure.

## B01 Additive completion in short variable with exact full primitive kernel

Stay on the R265/R269 selected high one-free e=1 true carrier: squarefree rough n~X<=C sqrt N, gcd(n,N)=1, q~Q in [const N^.52,C N^.6], 0<|t|<=C K with K~N/Q, true j=tq owner and positive w=N+j, |rho(q)|<=1 with literal keep/tag. Use only R260 gap-paid finite Brun projector on original full scope, c in C_J, |lambda_c|<=1, count N^o(1), gcd(c,n)=1. On this route no common rho across n,g is required for the low-conductor payment. Assume this row has no other t-dependent weight than an interval/progression indicator or a bounded number of those; arbitrary t masks do not give the completion norm below and remain outside this partial result. q-only weights may vary with g,n but stay one-bounded. No assumption of actual mask regularity.

For fixed g,n,c and q unit n, local factor as function of t is 1_(t=-N q^{-1} mod p)-1_(t unit p)/(p-1). Its unnormalized additive Fourier transform at h_p is zero if h_p=0; otherwise e_p(h_p N q^{-1})+1/(p-1) under transform convention sum_t Q(tq)e_p(-h_p t). Let e_m(x)=exp(2pi i x/m). CRT with h_p=h*(n/p)^(-1) mod p yields exact
 Q_n(tq)=1/n sum_(h unit n) e_n(ht) prod_(p|n)[ e_p(h_p N q^{-1})+1/(p-1)]
 =1/n sum_(h unit n) e_n(ht) sum_(d|n) e_d(h*(n/d)^(-1)*N*q^{-1})/phi(n/d).
d=1 phase 1. For q nonunit original kernel is zero, retain that mask. Formula includes t nonunits correctly by Fourier cancellation; do not separately insert t unit mask, which would change completion costs. This additive divisor expansion is distinct from taking absolute values of full q energy.

## B02 Reverse owner rectangles so that t Fourier L1 is cheap

For fixed g,c, split q into classes mod c (merge equal gcd a=gcd(q,c) and required t residue r, discard if a does not divide N). Brun c|N+tq then exactly t=r mod c/a, gcd(c/a,n)=1. q positive; for fixed q, the true owner interval for tq and physical w and t shell give integer t interval(s), split by sign and any fixed bounded interval masks. Decompose each actual t interval into disjoint maximal dyadic intervals from one containing tree, <=2 per depth per piece. For each I and class (a,r), collect q for which I chosen, with actual rho(q), q-only mask, unit condition. Then rectangle t in I intersect progression, q in actual selected set S_R. No discarded owner boundary; each q appears at most fixed O(log(2K)) times across all rectangles per g,c, since its class is unique. Even if different g/n have different rho this remains true.

For t interval/progression T_R let T_hat(h)=sum_(t in T_R)e_n(ht). Step c/a coprime n, hence for h!=0, geometric sum bounded by min(|T_R|,1/(2||h(c/a)/n||)). Summing all nonzero residues via permutation yields
 1/n sum_(h unit n)|T_hat(h)|<= C log(2n).
Full periods vanish for h!=0, so no K/n term even if K>n. This requires interval/progression t carrier; no claim for arbitrary signed t weights. Bounded number of pieces separately allowed.

For each d|n define actual reciprocal sum
 V_(R,d)(h)=sum_(q in S_R, gcd(q,n)=1) rho_g(q) e_d(h*(n/d)^(-1)*N*q^{-1}).
Exact rectangle value = 1/n sum_(h unit n) T_hat(h) sum_(d|n) V_(R,d)(h)/phi(n/d).
Keep b_g lambda_c with original signs across rectangles; no factor s (full physical q). t Fourier completion shifts only arithmetic kernel, not true physical support.

## B03 Pay low additive conductors, including original c and tuple restoration

Fix D=N^.39 (any fixed exponent <.4 works on high Q<=C N^.6). For d<=D use |V|<=#S_R, and
 sum_(d|n,d<=D)1/phi(n/d) <= (D/n) tau(n)*max_(m|n)m/phi(m) <= (D/n) N^o(1).
The last bound uses elementary fixed divisor bounds n<=C sqrt N; e.g. m/phi(m)<=tau(m) and tau(n)=N^o(1). If n small and D>n the inequality is still a valid upper bound. Thus each rectangle low-conductor cost <= C #S_R log(2n) (D/n) N^o(1). Sum all rectangles per g,c using O(Q log(2K)) total q memberships; sum g with actual |b_g|<=1, n~X and fixed divisor moment multiplicity <=C X log^C N (R226). Then total for fixed c <= C Q D N^o(1); restoring all gap-paid Brun c (N^o(1) terms) gives
 E_low << N^(.99+o(1)).
This is O_A(N/log^A N) for any fixed A. No s restoration, no unverified common coefficient, no use of actual rho cancellation on low conductors, no claim on t-mask rows lacking the geometric completion condition. Other scales/quotients not automatically paid. If an original coefficient has extra q-independent t weights, this proof only extends when a uniform completed L1 bound N^o(1) is explicitly shown; not assumed.

Remaining signed exact E_high uses d|n,d>D, h unit n, T_hat(h) times actual reciprocal sums, b_g lambda_c. Thus on verified interval-t scope E=E_high+O_A(N/log^A N), including gap already paid before completion. No bound claimed for d>D, especially d=n and actual rho signs, nor for all rows. Do not multiply this saving by previous alternative projection or shift estimates. Target original log-17+outer budget, genuine high conductor reciprocal correlation under actual retained history and owner classes. Do not use Weil for arbitrary rho. Need actual t mask/owner audit and original exhaustive consumer return.

## Terminal

Verified actual normalized cusp map in source; specified periodized compact bump Green identity using existing actual complex unfolding. F041 external family/Lean bindings still open. F043 exact signed additive short-variable completion and power-small low conductor d<=N^.39 on stated interval-t high one-free carrier; high conductor and exhaustive return open. Full87 prior 27408/32768 not re-censused, construction_ready=false. No production Lean edits, compilation, kernel replay, formula acceptance, external axiom or A/C/G19 changes.
