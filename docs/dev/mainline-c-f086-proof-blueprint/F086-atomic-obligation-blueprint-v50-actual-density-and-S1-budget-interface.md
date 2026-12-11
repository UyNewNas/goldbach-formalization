# F086 V50 — uniform literal marked density, actual beta precision and S1 density budget interface

Baseline V49 af7ab788509ab0042d7492eedbd2d01e0df026d1. DESIGN ONLY. Retain E=false, ALL16, H248, n48, B48, original K0/K*/Kseed. S1 explicitly uses K1=3380883/500000, not a newly strengthened requirement of the complete original K. No new axiom, Lean edit/build, numerical replay or scope expansion. Sources: frozen paper b09e5791235ea2249ebc100db9d728251b276efa, sieve-appendix.tex sv:literal-density, sv:euler-ratio, sv:first-exit, sv:upper-projection, sv:finite-realization; argument.tex current-raw-density/current-mertens/current-upper-density/current-positive-product; numerical-appendix.tex upper table; formalization short docs/FORMULA_LOCK_1106.md S1 budget; V41, V45–49. This explicitly derives target/prefix deletion uniformity, same-physical beta normalization and parameter order, and identifies the minimal shared S1 supplier. It does not prove the external classical raw Rosser exit-series inputs, shared Medium, or actual G1–16 primitive certificates.

## 1. Actual fixed-rank literal density: uniform deletion of BN

Fix a common physical Q=N^lambda, parent B squarefree with fixed bounded labelled rank, all marks of exponent >=c>0, product B<=N^lambda, residual R=N^L with L>=ell>0, literal cutoff z=N^t, t in fixed compact [tmin,tmax] positive. For upper s=L/t in compact subset of (1,infinity); for lower s in compact subset of [2,infinity) with first square from t<=L/2. Use physical g_M(p)=1_(p>2,p not dividing M)/(p-1), M=BN, and g0(p)=1_(p>2)/(p-1). M<=N^(1+lambda) so omega_pf(M) <=(1+lambda)logN/log2 and number of p|M with p>=N^d <=(1+lambda)/d for every fixed d>0. This includes N with many small factors: do NOT bound deletion of all target primes by a power saving.

For upper or lower residual tree and any first exit e=(p1,...,pj), normalize its contribution by V_M(z). The nonnegative normalized exit weight is
 E_M(e)=g_M(e)/prod_(p_last<=p<z)(1-g_M(p)).
If all exit primes avoid M,
 E_M(e)=E_0(e)*prod_(p_last<=p<z,p|M)(1-g0(p)).
Otherwise E_M(e)=0. In either case 0<=E_M<=E_0. The parity sign of the TOTAL density is + exit sum for upper, - exit sum for lower. One must not assert monotonicity of signed density without this identity.

For each retained earlier slot i<j, full residual square gives 2 t_i <= L-S_(i-1), hence remaining L-S_i >=(L-S_(i-1))/2. Upper first residual cube is odd; lower first residual square is automatic on s>=2 even-first-exit tree; each subsequent non-tested slot square follows from preceding cube and ordering. First failed test at j gives 3 t_j >=L-S_(j-1)>=ell/2^(j-1). Thus all exit primes >=N^(ell/(3*2^(j-1)))=:N^d, for fixed j. At equality include in literal failed-test predicate. This bound is for FIXED RANK exit only; no uniform positive exponent for unbounded raw exit rank.

Uniform fixed-rank error: for p>=N^d, g0(p)<=2/p eventually. By Mertens on fixed positive exponent intervals, prod_(p_last<=p<z)(1-g0(p))^-1 is bounded by a constant depending on d,tmax, independent of N or exit. Sum E_0 over all ordered j-tuples ignoring exit predicate <=C_d*(sum_(N^d<=p<N^tmax)1/p)^j=O(1). Contributions with an exit prime dividing M are <=C_d*j*(sum_(p|M,p>=N^d)1/p)*(bounded reciprocal sum)^(j-1)=O(N^-d). For surviving tuples, 0<=1-prod_(p|M,p>=p_last)(1-g0(p))<=sum g0(p)=O(N^-d). Thus |sum_rank_j E_M-sum_rank_j E_0|=O(N^-d) uniformly over physical s,L,t and all actual B with fixed bounds. No need to compare a potentially signed AP error by this density argument.

Let P_J(M) sum nonnegative normalized exits of rank <=J and P(M) all ranks. Pointwise P_J(M)<=P(M)<=P(0). Use original registered classical positive exit-series convergence uniformly on compact parameter ranges and raw one-sided bounds for g0 (frozen Suzuki Prop 11.8/Lemma 14.7). Choose J first to make omitted g0 tail arbitrarily small, then N large for fixed-rank comparison. Therefore P(M)=P(0)+o(1) uniformly and the literal upper/lower ratios F(s),f(s) transfer to actual g_BN, including both directions of the density. This is a finite sandwich proof, not invoking a new analytic theorem. The exact external raw ordinary exit-series/normalization statements must be supplied as registered manuscript inputs or existing proved declarations, not added as axioms. When lower s<2 ordinary lower baseline zero, do not apply this formula. At s=2 use admitted actual lower input and V45 structural cutoff payment as needed. Upper s in [1+reserve,3] can use direct first-cube identity if desired, but H recurrence reaches larger s, so no extrapolation of the closed form.

## 2. Uniform Euler normalization and marked measure bridge

For M=BN and z=N^t, t>=tmin, exact Euler ratio from manuscript
 V_M(z)/(2 C_M prod_(p<z)(1-1/p))
 =prod_(p>=z)(1-1/(p-1)^2)^-1 * prod_(p|M,p>=z)(1-1/(p-1)).
Bound log of first product by O(sum_(n>=z) n^-2)=O(1/z). Second has O(1/tmin) primes since M<=N^(1+lambda), each log O(1/z). Uniform log ratio O(1/z). With original Mertens theorem, V_M(z)=(2 exp(-gamma)+o(1))*C_M/(t log N). Also C_M/C_N=prod_(p|B,p not dividing N,p>2)(p-1)/(p-2)=1+O(N^-c) since bounded mark rank and all large. C_N bounded BELOW by fixed positive twin-prime product (convergence of sum 1/(p-1)^2), no uniform upper constant needed. Parent density leading term using g_M and physical L:
 V_M(z) F(L/t)=4 C_M A_+(s)/(L log N)*(1+o(1)) (interpret absolute additive o if coefficient zero), likewise f/A_-.
For fixed positive weighted labelled family sum over B with weight sigma(B)/phi(B), multiply by pi(N)~li(N) and normalize Theta_Q=4 li(N) sum_B sigma(B) C_M/(phi(B)L log N). V41 absolute-to-relative conversion only when limiting marked mass>0; zero mass use absolute o(H_N). Preserve same physical Q and cutoff; auxiliary cover does not enter density.

## 3. Actual common small-beta precision, no fixed-epsilon little-o

Read ImbalancedChen/ActualSmallRosserDensity.lean at V49 blob 964f2774dc2900a6e6dda0d5f8f833ada2803d4a. The actual declaration exists_actualSmallRosser_density_sandwich gives universal C,Kdim, for 0<e<1/8, after choosing D0(e), every D>=D0 and even N, actual lower/upper small Rosser weights on actual target-deleted prime carrier w=D^(e^2), L_beta=D^e; relative error
 E(C,Kdim,D,e)=C[exp(-1/e)+exp(sqrt(Kdim)-1/e)*(e log D)^(-1/3)].
Use full carrier cap>=w (ceil w sufficient); not the finite carrier with missing small primes. This theorem is about same actual polynomials, not arbitrary beta. Marked state B all primes>=N^c, choose w<N^c so carrier excluding BN equals carrier excluding N; for both parities use identical actual small polynomials. Even N removes 2.

Fix small r>0 compatible with all finite physical-to-aux support reserves and stable positive cutoffs, set D=N^r, w=N^eta0 with eta0=r e^2, beta level=N^(r e). At fixed e, limit E tends to C exp(-1/e), not zero. For actual rounded rough signed a_B(d), |a_B(d)|<=1, support primes>=w and <=N^cmax, so
 Aabs_B=sum |a_B(d)|g_M(d) <= prod_(w<=p<=N^cmax,p not dividing M)(1+1/(p-1))
 <= prod_(w<=p<=N^cmax)(1-1/p)^-1 <= C0/eta0
by Mertens, for fixed e then N large, uniform over B. No factor growing with number of rough alphabet words. Unique decomposition d=rough*small and sign attachment OW05 yields exact signed physical density
 Dphys_B= V_M(w) sum a_B(d)g_M(d)+Err_B,
 |Err_B|<=E V_M(w) Aabs_B.
Using section2, |Err_B|/(C_M/logN)<=C1 E/eta0^2. Since eta0=r e^2, limsup_N <=C1 C exp(-1/e)/(r^2 e^4), tends to0 as e->0. This makes actual beta attachment arbitrarily accurate with support exponent r e tending to0. No circular choice of rank or mesh: choose common reserve r, e, eta0 first, then J0>theta*/eta0+2, then rounding mesh tau sufficiently small for fixed J0 and actual wall discrepancy; fixed moment order and trim selected after rank and reserves. For fixed positive compact family of B, coefficient rounding absolute g_M error O(C_eta0,J tau)+o(1) from OW04, multiply V_M(w) gives normalized O(C_eta0,J tau/eta0). Choose tau after e to fit allowance. Actual physical-to-aux reserve must absorb beta level r e and endpoint padding; choose r below that reserve. If different finite policies share a common coefficient, pick common minimum reserve before e, not a different beta for each discrepancy. For each finite family positive weights, density errors absolute before summation and no pointwise prime-count claim.

For upper rough projection V_M(w) T_rough^+ <= T_full^+, lower reverse, by first-exit identity truncating exits below w. Add rounded density error in correct direction. Beta pointwise sign a_B B_sign >= a_B I_small for upper, <= for lower, from V46; negative coefficients attach opposite polynomial. Together sections1–3 yield actual ordinary residual base density (conditional registered raw input, exact source/gate binding), not a proof of signed PP. On projection/rounding the small prime B carrier disjointness is mandatory. Do not substitute source-only root jointPresievedSigma upper for arbitrary recursive lower. F086 descendants use common construction at every fixed precision before N grows.

## 4. Correct S1 shared upper-density budget (exact integer arithmetic checked)

short docs/FORMULA_LOCK_1106.md specifies S1 candidate S={G1,...,G16}, K1=3380883/500000=6.761766, K*=6.761767, K0=6.7619, Kseed=6.81. Original full K=6.7617368 and full gains are S2, not a required F086 S1 supplier. Current-turn exact arithmetic on frozen four readable base endpoints and G1..G16 lower endpoints:
 base numerator at 10^14 =680932614173843,
 E1^+ numerator =676173504088652,
 K1 numerator=676176600000000,
 K1-E1^+ numerator=3095911348,
 K*-K1 numerator=100000000.
Thus E1^+=6.76173504088652, K1-E1^+=0.00003095911348, allowable EACH independent error strictly less than 1547955674/10^14=0.00001547955674 if equal. This is an exact sufficient budget comparison, not replacement of the original two u values. Lock quotes E1^++2u≈6.761759603294178 and strict slack >6.39e-6. This turn did not locate exact rational u source; do not assert fresh exact u comparison or choose new u. Use original F036 scalar proof and actual F037 two distinct allowances u. No claim G1–16 all accepted. G17–G22 S2 only by default, but shared actual geometry cannot be removed. Not counting nonnegative savings requires proof that actual policy changes telescope and omitted changes nonnegative, preserving ancestry; deleting actual actions is different and needs revised same-rho pointwise/density/PP licences. Do not ask mainline A to complete full original K unnecessarily or count candidate endpoint as actual density.

Minimal F086 positive switched shared interface:
 (i) actual rho_N^up squarefree, gcd(q,N)=1, support<=N^theta*, uniformly bounded; divisor sum nonnegative and majorizes original rough indicator (F023 etc);
 (ii) for this IDENTICAL rho, S_N=sum rho_N^up(q)/phi(q) <=(K1+o(1)) C_N/log N (F037 S1);
 (iii) for this IDENTICAL rho and actual finite admitted positive switched source families, signed PP with exact coprime mean (F041/F043 shared).
Then original current-positive-product gives limsup count/H_N<=K1 J, and all frozen Seed/70+36 action estimates safe by K1<=K*<=Kseed and nonnegative switched costs; root n48 uses K1<=K0. For original action J2 variable-kernel saving rescale same entire switched cost consistently: nonnegative reduced upper mass M0-G>=0 (same-domain upper envelope reduction), actual K1*(M0-G)<=K*(M0-G). Never multiply a favorable gain by larger K while charging baseline at smaller K. No stronger full K or extra G17..22 budget needed for S1. For ordinary density the same physical marked rho_B^± is NOT this unmarked rho^up; use sections1–3 and separate exact marked signed PP. Distinguish the two rho interfaces and preserve each internally.

## 5. Supplier reuse and remaining proof boundary

ActualSmallRosserDensity.lean blob above: exact actual small polynomial theorem, source read not new kernel receipt. ActualUpperDensityAssembly.lean e363dee459e99b2be6f83f2c70b15f8968fd4817: compiled_physicalDensity_le_currentK_of_raw_and_coefficient_budget and exists_actualSmallRoughRho_density_le_currentK_of_full_policy_limits; explicitly conditional on actual full-policy raw integral limit. Do not apply full-currentK endpoint to S1 unless hypotheses proven; use parameterized theorem exists_actualSmallRoughRho_density_le_of_full_policy_limits and adapt actual K1 or its original generic inequality. P5OriginalFixedCommonBetaDensityEnvelope.lean da9a06f626f7e435edc3decd37b8b37129b99e8b provides source-only finite normalized envelope at fixed precision, not sharp H/h or K1 density. Need raw ordinary exit-series registered source binding; actual original G1..16 density integrals and finite approximation from A; actual F041/F043 medium non-diagonal from B. Do not introduce a new external theorem by treating historical numerical receipts as axioms.

## 6. Atomic ledger

DN01 retained square recursion -> fixed-rank exit prime lower bound.
DN02 exact normalized target-deletion product -> nonnegative rank comparison for both parities.
DN03 fixed-rank deleted slot and multiplier bound -> uniform O(N^-d).
DN04 finite sandwich + registered original exit series -> literal actual marked raw F/f (conditional registered classical input).
DN05 Euler product tail and mark factors -> uniform normalization.
DN06 actual small beta source carrier + common D=N^r -> exact physical density error formula.
DN07 Mertens rough absolute sum -> normalized beta error bound.
DN08 e->0 first in design, fixed e before N, tau afterwards -> arbitrary directed allowance.
DN09 projection and actual sign attachment -> same physical ordinary base density (conditional DN04 and actual gates).
DN10 exact S1 G1..16 integer sum and K1<K* — CHECKED current arithmetic, original u exact check remains F036.
DN11 K1 positive product transfer and uniform action/root constant compatibility — explicit conditional design, same-rho F023/F037/F041/F043 OPEN.
DN12 ordinary signed PP + density and V49 no-medium -> actual marked base (OPEN shared Medium and source binding).
DN13 actual marked/switch count + V41–48 and original certificates -> H248/F086 (OPEN).
F086 DESIGN_OPEN / construction LOCKED. No new Lean credit. F086-local mathematical density transformations explicit; do not repeatedly split already derived numerical, Brun or density identities. Remaining substantive proof design bottleneck is shared restricted Medium and the actual mainline A upper-density provider, registered original ordinary sieve input binding and actual physical coefficient realization; raw exact witness import and kernel checks are implementation obligations, not solved by historical replay.
