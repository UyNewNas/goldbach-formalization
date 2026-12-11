# F086 V31 — exact atom restoration, collision and trim power reserves

Baseline V30 499fb7463cea7d45307a166023ce1dedbc935f9a. DESIGN ONLY, no Lean source/build, no numerical replay, preserve F086 S1 E=false, original 16 policies, complete negative domains, H248, n48, K0, B48. Source frozen paper b09e5791235ea2249ebc100db9d728251b276efa, distribution-coefficient-completion-20261010.txt and distribution-prime-product-completion-20261010.txt §§2–5 (exact tensor (T), collision (C), smooth trim, HB, SW). This note supplies exact finite algebra and power error proofs, not a replacement for the missing F041/F043 analysis.

## 1. Correct Part3 API and two distinct source families

Inspected Part3DistributionTargets.lean blob 178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6. UniformPrimeProductTarget(k,cap,Q,rho,W) has Q(N),rho(N,q) independent of the family member i; W(N,i,t) may vary. Thus cannot encode different rho_i as varying i in one call. Ordinary marked signed sieve has rank ONE on the prime OUTPUT p, with all old marked primes and residual sieve primes in the full modulus q=b*r. Switched positive U has original rank k (finite separate ranks), with labelled source product m and the one common compact upper coefficient rho. Do not put old marked primes both in q and in source m. No claims of arbitrary W admission.

For each fixed chart, sign and coefficient choice construct its own Q,rho family. To apply raw PP theorem to several coefficients, either prove each finite fixed coefficient family separately and take maximum C,N0, or prove a stronger parametrized theorem in shared F043 which explicitly varies Q,rho with coefficient labels. The latter is not the existing raw Prop. The local HB/medium atom family is not finite in N (dyadic lengths, Fourier parameters vary); must use actual uniform RestrictedMediumTarget for all admissible atoms with fixed common parameters and SW constants. Do not use a maximum over N-dependent atom sets as if a constant independent of N.

## 2. Exact convolution and sign restore

Choose finite common disjoint half-open interval alphabet on exponents (strict order equalities treated by V28 if proper walls). For each fixed residual word of rank m with multiplicities m_res,I, its accepted squarefree sorted products have coefficient sign (-1)^m. Unique factorization gives unrestricted ordered convolution T_J(n)=prod_I m_I! / prod_p v_p(n)! on precisely the multiset support with primes in their prescribed label intervals; zero elsewhere. Proof: independently assign the v_p copies in the labelled slots of each I, count by multinomial; product over disjoint I. Empty group returns delta_1 and 0!=1. For squarefree residual products division by M_res=prod_I m_res,I! gives exact sorted residual coefficient. Original old labels retain their original order/occurrence; when they form a whole product of interval indicators they are NOT divided by marked factorial. If old labels share intervals but order constrained, first refine to disjoint boxes, or represent their original finite permutations and restrictions exactly; do not silently replace sorted old labels with arbitrary orders. At ties/repeated old primes use actual source mask, or original count boundary/collision payment with explicit direction.

For disjoint marked/residual prime ranges (old primes above z), and original whole-box label products, combine old and residual slots into J. Let M_j be product of factorials of interval multiplicities in group j of a fixed three-group partition. Normalize gamma_j=T_(J_j)/M_j. Then 0<=gamma_j<=1 by multinomial bound. Associativity and commutativity of finite Dirichlet convolution prove T_J=(prod M_j)*(gamma1*gamma2*gamma3). The same modulus coefficient on original squarefree rough support is
 rho_atom(q)=s*(prod M_j/M_res)*1_sf(rough(q))*(gamma1*gamma2*gamma3*beta_sign)(q).
Here s is actual sign including upper/lower orientation, beta_sign selected by sign (V30); small/rough factorization unique, so attach beta to group3 without increasing abs gamma3 above1. The formula assumes original squarefree rough product; for source that permits repeated old marks retain those separately, with original multiplicities. A global squarefree mask cannot be inserted for free. All actual count/density/PP preserve same original rho. For estimates only, remove the mask via §3. The restoring scalar is fixed per word/partition, bounded by factorial of fixed total rank times fixed mark weight. When partition depends on HB length, choose BEFORE the integer or error signs are inspected; identity remains valid for each length. This is exact algebra, not a density replacement.

For fixed source weight W define E_N(q;W)=sum_t W(t)*(indicator_modEq - indicator_coprime/phi(q)). Then PP(Q,rho,W)=sum_{q in Q}rho(q) E_N(q;W). Extend rho by zero, or use common finite support union, and expand exact finite sums:
 PP(Q,sum_a c_a rho_a,W)=sum_a c_a PP(Q_a,rho_a,W).
No positive assumption on rho_a or c_a; triangle applied AFTER signed estimates of each atom. Density has identical linearity but is evaluated with original mask. Variable source weights separate linearly as well. For ordinary receiver pi(N) mean may be used directly (§5), not mixed with switched M_N.

## 3. Explicit collision power error (both signs)

Let q<=D=N^theta, fixed theta<1, and rough collision p^2|q with p>=w=N^omega, omega>0. Take N large w>=2. Finite union bound using integers rather than only primes:
 #bad q <= sum_(n>=ceil w) floor(D/n²) <=D/(ceil w-1),
 sum_bad 1/q <= (1+log D)/(ceil w-1).
Proof for each n write q=n² l, harmonic sum l<=D/n² <=1+log D; tail sum 1/n²<=1/(ceil w-1) by integral or telescoping comparison. From V30 CP01/02,
 q/phi(q)=sum_(d|q)mu(d)^2/phi(d)<=e(1+log D).
Hence sum_bad 1/phi(q)<=e(1+log D)^2/(ceil w-1).

For fixed k and bounded source weights, product representation R_k(m)<=tau(m)^k: each ordered slot divides m; prime restriction only reduces count. HB weights of fixed divisor powers and fixed log factors also obey N^epsilon bound on m<=C N for any epsilon>0. Elementary divisor bound: for any delta>0 split primes at 2^(2/delta); for large p, (a+1)<=2^a<=p^(delta*a/2); for finitely many small p, sup_a (a+1)p^(-delta*a/2) finite by exponential decay. Multiply finite constants. Therefore tau(m)^K<=C_(K,epsilon) m^epsilon for each fixed K. Applies to product convolution coefficient (including restored scalar) on q<=D and to m<=CN. No tau(0).

For every q>=1, |E_N(q;W)| <= C_eps N^eps*(CN/q+1+CN/phi(q)), including m=N and repeated source primes. Proof group by product m and use at most CN/q+1 integers in residue class, coprime term bounded by total source representation mass. With |removed coefficient|<=C_eps N^eps, summed collision error <= C_eps N^(2eps)*(N(1+log D)^2+D)/(ceil w-1). Choose eps<omega/8 and absorb logarithms by N^(omega/4) eventually. Since D<=N, error O(N^(1-omega/2)) after enlarging constant. Thus for every A>0 it is O_A(N/log^A N). This estimate applies only to actual difference supported on bad q with bounded multiplicity, not arbitrary truncation of a signed coefficient. Original rho retained in finite count and density. Positive floor and actual support cap must be checked per family, including beta inflation (V12).

## 4. Explicit short-product trim and dyadic ownership

Let source product m<=N^(1-kappa0) with fixed kappa0>0. For N large this excludes m=N. For any m≠N, sum_{q|N-m,q<=D}|rho(q)|<=C_eps N^eps*tau(|N-m|), so sum over trimmed products and multiplicities <=C_eps N^(1-kappa0+3eps) (same elementary tau bound). Mean contribution bounded by total trimmed mass times sum |rho|/phi(q)<=C_eps N^(1-kappa0+2eps)*e(1+log D). Choose eps<kappa0/12; absorb logs, obtain O(N^(1-kappa0/2)). Smooth trimming with bounded multiplier supported in m<=C' N^(1-kappa0) same proof for sufficiently large N (C' fixed). If a different error includes m=N, pay it separately by C_eps D N^(2eps) using representation at m=N and #moduli, then theta<1; never apply tau(0). Long region is then at scale x between c*N^(1-kappa0) and C*N with constants from fixed rank/HB charts; choose kappa0 after actual moment orders as source.

For coefficient group j with endpoint support <=E_j, split into dyadic half-open [2^a,2^(a+1)), a>=0. These are disjoint and include q=1 at a=0. Define gamma_j^a(q)=gamma_j(q)*indicator of owner. MediumAtom.factorCarrier uses inclusive Icc(ceil Q,floor(2Q)); insert zero on upper endpoint q=2Q, so exact sum equals half-open owner. Set Q_j=2^a<=E_j for nonzero block, including unit. Positively powered M inequalities are inherited from the endpoint upper E_j gate. No uncontrolled factor2 inflation for Q_j; if true endpoint support bound used E_j, Q_j<=E_j. For continuous source dyadic partition use exact smooth partition as frozen source, not coefficient dyadic owner in its place. Number of group triples <=(1+log_2 D)^3 for bounded D; include all finite coefficient/word and group partitions (fixed graph). The source HB rectangles and Fourier modes have separate fixed logarithmic L1 budget. Need true uniform Medium constants, not per-dyadic-atom constants.

## 5. Exact ordinary rank-one mean route and signed restoration

For ordinary source W=indicator of primes p<=N (rank one), define pi_N=#primes p<=N and pi_N(q)=#primes p<=N coprime q. For actual signed coefficient sigma on full physical q, and AP defined by p≡N mod q, exact
 sum_q sigma(q) AP(q)
 =pi_N*sum_q sigma(q)/phi(q)
  +sum_q sigma(q)*(pi_N(q)-pi_N)/phi(q)
  +PP(1,N,N,Q,sigma,W).
Use exact source prime/centre definitions; if AP carrier differs, bind source bijection first. Subtract the original centre term as V30. V30 CP06 pays coprime correction, CP07 centre. This alternative uses pi_N consistently through finite count and asymptotic; no need to convert signed PP to li-error at all for this F086-local receiver. To get same leading normalization multiply the directed upper/lower density bound by pi_N>=0 and use prime number theorem pi_N log N/N->1 (original source), and finite chart reciprocal mass. Do not multiply inequalities by negative density; instead bound normalized pi_N times directed comparator using convergence and finite absolute comparator bound. No assumption of quantitative pi_N-li_N required for this local route; legacy li-based consumer may require it, do not claim its error has been proved. The signed PP term itself is still open. For switched source M_N is marked cofactor mass, not pi_N.

Restore finite errors with fixed L1 scalar sum. In each actual retained chart local analytic block bound <=C x/(log x)^B, x>=c N^(1-kappa0), x<=C' N, so <=C''N/log^B N. If sum of absolute scalar/profile/Fourier weights and block count <=C0(log N)^L for fixed L, request B=A+L+1 from actual uniform theorem, obtain O_A(N/log^A N). Add collision/trim and other genuine power errors. All exponents fixed before N; if L not supplied from actual source, this remains a conditional log payment, not proof of F043. For ordinary count A=3 suffices for o(H_N); switched uses same choice after full family restoration.

## 6. Atomic construction inventory

| ID | Direct inputs | Single output |
|---|---|---|
| AR01 | raw Part3 type | Q/rho fixed per caller; rank-one vs switched rank-k |
| AR02 | disjoint labels and multiset | exact multinomial convolution |
| AR03 | AR02, squarefree residual | residual factorial exact ownership |
| AR04 | original labelled occurrences | no marked factorial loss |
| AR05 | fixed partition, convolution associativity | normalized group coefficients and scalar |
| AR06 | beta small/rough uniqueness | one-bounded third factor |
| AR07 | actual original masks | exact masked coefficient identity |
| AR08 | finite sum algebra, zero extensions | signed PP linear restoration |
| AR09 | elementary divisor product | tau^K<=C_eps n^eps |
| AR10 | bad q union, harmonic | bad modulus count & reciprocal bound |
| AR11 | CP01/02 | bad reciprocal totient bound |
| AR12 | fixed rank representation, congruence count | per-q discrepancy absolute bound |
| AR13 | AR09–12, omega>0 | collision O(N^(1-omega/2)) |
| AR14 | trim excludes m=N, divisor sum | short-product power error |
| AR15 | m=N, theta<1 | exceptional exact-product payment |
| AR16 | disjoint dyadic ownership | exact factor split incl unit |
| AR17 | endpoint Q_j<=E_j, positive monomials | inherit M size gates |
| AR18 | fixed cap D | polylogarithmic group block count |
| AR19 | prime rank-one exact coprime mean | pi_N same-coefficient decomposition |
| AR20 | CP06/07, PNT, directed density | normalized rank-one main/error apart from PP |
| AR21 | actual uniform analytic block, fixed L1 loss | restored O_A(N/log^A N) (conditional) |
| AR22 | actual source compiler, SW/HB/Brun/Medium theorem | full F043 actual family (OPEN) |

AR02–20 have explicit finite or elementary derivations under listed actual source bindings. AR01 is exact API audit. AR21 needs genuine uniform bound and L1 budget. AR22 remains core analytic supplier; V12 size inequalities alone do not show UniformAuxiliarySW, common interval/phase or the non-diagonal spectrum estimate. No new F041 spectral work or scope expansion. V30 lower receiver, V28 boundary, V25 Seed, V19 H248, V22 n48 untouched; no numerical replay, no Lean compile, no new axiom/sorry/admit/native_decide/unsafe. F086 DESIGN_OPEN / construction LOCKED.
