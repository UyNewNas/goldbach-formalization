# F041/F043 atomic design round 10 — actual U11 reduced-parent coefficient, full-square gates and switched U9 census

Baseline c9b04b26b2bbf9dfbb425e4f93d52efdd8c4bbd4. DESIGN ONLY. Original 1106 F041/F043, S1 b=3/4, S2 unchanged. Both complete proof designs must close before any Lean construction. No Lean edits, new assumptions, compiler jobs, external theorem-body expansion or A/C/G19 edits.

## 1. Exact recovered consumer family and inputs

Historical fa22a56829ee880404516a36d498ce27dcb32f92, root ImbalancedChen:
- P5ZU11LoweredSignedPP.lean blob 2e73749b7b62a28f6190d702a8837025c3c48943: actual U11 lowered-parent marks, fibre, A, actualSignedPP, signedAP_eq_actualPP_and_corrections, eventually_reduced_parent_upper_actualPP. Existing source explicitly uncompiled; no acceptance inferred.
- P5ZU11LoweredCutoffFiniteRosser.lean: original_carrier_order, reduced_physical_cutoff_le_first, reduced_physical_level_legal, multiplier_coprime_lowered, rosser_support_dvd_lowered, actual row upper. Four slots are t.1.1<t.1.2<t.2.1<t.2.2, all primes in chenAdditivePrimeCarrier N. Descending order for manuscript coordinates is v0=t.2.2,v1=t.2.1,v2=t.1.2,v3=t.1.1. 
- P5ZU11SelectedLargestOrdinary.lean blob c89a90e53258d611206aedec79df3fbd541bcd06: original selected I={largest}, fullSquares, selectedSquares, parentGate, cap_le_Lambda, reducedCutoff.
- P5ZU11SelectedOrdinaryCentrePaid.lean blob 7b9c0dd7ac42210c34f992e1ddc36341ee63b02a: prefix_product_le_power, reduced_level_cap, eventually_reduced_parent_upper_centre_paid. 
- ActualSmallRosser.lean blob 7694cfab8b78a5df4a927ed14878935d2b4855f1: mem_actualSmallPrimeFinset, actualSmallPrimeProduct_primeFactors, actualSmallRosserSupport_squarefree, actualSmallRosserSupport_smallPrimeSupportedAt, actualSmallRosserPlus_active, actualSmallRosserPlus_abs_le_one.
- Pinned upstream subfish-zhou/goldbach-lean 09b97db5764ade1246bfb77206baa1b124760958, MathlibNt/SieveTheory/LiLiuPrereqWFSmallRosser.lean blob 683165872a234d7feedd52824231592fbd7daa47: UpperAdmissibleSet, LowerAdmissibleSet, upperWeight_apply, lowerWeight_apply, upperWeight_active. Upper tests on odd ranks are prefix INCLUDING current prime times its square, i.e. preceding prefix times cube. Lower tests on even ranks. No new analytic theorem.

Exact parent inputs: N>1 eventually even, same original E, T subset source N E, lower<=upper, parentGate lower upper nu, delta>=0, xi>=0, lower 3-xi>0, nu-prefixSum upper-20delta>0, rho>0, actual first lower wall and four upper walls as in eventually_reduced_parent_upper_actualPP. Fixed Z=N^min(lower 3-xi,(nu-prefixSum upper-20delta)/(2+rho)); R=N^(nu-prefixSum upper-20delta). Keep these literal Z,R and original T. b(t)=product of four labelled primes. No assertion about arbitrary T satisfying all frozen PP mesh gates; actual selected-parent winner family still must be bound.

## 2. New exact atomic proof chain: one-bounded signed physical coefficient

D10-U01 input original_carrier_order and T subset source; output four positive distinct strictly ordered primes, b squarefree. Derivation: distinct primes have pairwise coprime product, each exponent one. No multiplicity beyond this original tuple.

D10-U02 input reduced_physical_cutoff_le_first, hxi, hfirst, N>=1; output Z<=t.1.1 for every t. Existing source call. No new lower wall.

D10-U03 input actual mark (t,d), active definition, original ActualSmallRosser. Output d>0, d squarefree, every prime factor p of d satisfies p<Z; all four prefix primes >=Z. Derivation: d divides actualSmallPrimeProduct N ceil(Z) Z, whose primeFactors equal actualSmallPrimeFinset, and membership gives p<Z. This strict real inequality includes integer and noninteger cutoff and d=1.

D10-U04 input U01–U03. Output b(t) coprime d and q=b(t)d squarefree. For any prime dividing b and d, p>=Z and p<Z contradiction; then product of two coprime squarefree integers is squarefree. No replacement by squarefree analytic comparison.

D10-U05 input U01–U04. Output injective modulus on original marks. Proof: for fixed parent cutoff Z, q prime factors >=Z are exactly the four prefix primes, q prime factors <Z exactly those of d. Both directions by prime divides product iff divides a factor. The four-prefix tuple is uniquely the increasing enumeration of the former set (first min, remove, repeat three times); d uniquely product of latter, including empty product 1. Equivalently recover d=gcd(q,actualSmallPrimeProduct N ceil(Z) Z), then b=q/d. If varying row cutoff also satisfies U02, uniqueness can instead use four largest prime factors; not needed for this fixed-parent consumer. Do not transfer to overlapping p2-cutoff or multisets with repeated slots.

D10-U06 input U05 and abs_A_le_fibre_card; output forall q |A N T Z R q|<=1. On fibre empty A=0; on singleton A is literal markWeight, with abs<=1. In fact on physical support, A=actualSmallRosserPlus N ceil(Z) Z R d for unique mark. The original signed A occurs on both discrepancy and mean; no absolute-value replacement.

D10-U07 input existing parent_moduli_physical_data and U04,U06. Output q>0, gcd(q,N)=1, squarefree q, |A(q)|<=1 and q<=N^(153/256)<N^(3/5)<N for N>1 on physical support. Existing cap proof is actual; no use of fictitious auxiliary level.

## 3. New exact full/selected-complement square payment

D10-G01 input parentGate, upper walls, N>1. For descending four prefix primes P_1>P_2>P_3>P_4, define v_j=log_N P_j. Upper walls imply v_j<=upper(j-1). Each original full square at upper is strictly <nu; replacing by v_j preserves. For I={first/largest}, each unselected square within first four equals its full square because only selected slot precedes it. Outputs all seven original prefix tests, no extra selected subsets claimed.

D10-G02 input d nonzero upper Rosser coefficient and pinned upperWeight_active. Write distinct decreasing d-primes r_1>...>r_l, D_j=product_{i<=j}r_i, D_0=1. For odd j, UpperAdmissibleSet gives D_j r_j^2=D_{j-1}r_j^3<R. Hence D_{j-1}r_j^2<R. For even j>=2, previous odd test gives D_{j-2}r_{j-1}^3<R; D_{j-1}r_j^2=D_{j-2}r_{j-1}r_j^2<=D_{j-2}r_{j-1}^3<R. Output all tail squares D_{j-1}r_j^2<R, also empty tail vacuous. No need to assume upper Rosser tests every prefix.

D10-G03 input G02, b<=N^prefixSum upper (existing prefix_product_le_power), literal R and delta>=0. Output b D_{j-1}r_j^2<b R<=N^(nu-20delta)<=N^nu. Each appended prime is <Z<=smallest prefix by U03/U02, so this is the full-square condition on concatenated literal ordered prefix + d-primes. Since I={largest} appeared already, selected-complement equals full for every tail slot. All logarithms legal because primes>=2 and N>1. Physical coefficient and residual level not changed.

D10-G04 input U01–07,G01–03. Output exact original full and I={largest} selected-complement square gates at nu, literal cap and squarefree coefficient. This pays the stated selected-largest parent only, not other U11 methods, switched families or universal mesh factorization.

## 4. New exact signed small/rough split of the original Rosser tail

D10-R01 input U03, fixed original small-prime cut w with 0<w<=Z (must be the actual cut chosen by the original family, not newly imposed on it). Split prime factors of d into h with p>=w and e with p<w, products h,e. Output d=h e, coprime h,e, unique because squarefree and disjoint tests. For d=1 both equal 1. Rough part ordered first; h is determined by physical q and original split.

D10-R02 input R01, literal upperWeight_apply with cutoff R. For each fixed rough h, let j_h=omega(h), H_ok=all odd-rank upper cube tests on h and h<R. If H_ok false, every e gives zero: failed h-prefix test is unchanged by appending smaller primes, or he>=h>=R. If H_ok true, original total strict level he<R is exactly e<R/h; each test on small factor at its internal rank j is required exactly when j_h+j is odd, and is h times its internal prefix times its square <R, equivalently internal prefix times square<R/h. Thus require upperWeight on small e if j_h even, lowerWeight if j_h odd. Sign (-1)^omega(he)=(-1)^j_h (-1)^omega(e). This gives exact identity for the actual original Rosser coefficient:
upperWeight(M_Z,R,h e)=1_{H_ok} (-1)^j_h * beta_{parity}(M_w,R/h,e),
where h and e lie in their original divisor carriers, M_Z=actualSmallPrimeProduct N ceil(Z) Z and M_w the same at w. It follows from factorization, disjoint prime carriers and the two pinned explicit weight definitions; zero cases match including d=1, e=1. No positivity claimed for lowerWeight.
D10-R03 input R01–02, U05 and original t in T. Output physical A(q) can be written as the original prefix membership times signed rough coefficient and exact one-bounded small Rosser beta, with no change of q, signs or mean. If the original w=N^omega with omega>0 fixed, number of rough primes <= floor((153/256)/omega) by product cap. This is a finite rank bound, not the whole frozen three-factor tensor. Need actual fixed causal mesh membership, original remaining split gates, uniform coefficient-factorability and all actual family instances before applying F043. FRONTIER remains; no arbitrary selector licensed.

## 5. Exact U11 centre and singleton transfer design

D10-C01 input U06,U07, signedAP_eq_actualPP_and_corrections, E0=pi(N)-trueLogarithmicIntegral N. Output exact AP sum = sharp PP + E0 * sum A(q)/phi(q) - sum A(q)*d_q/phi(q), d_q=chenPrimeDivisorCount N q. Unlike round 9 moving primeAPError, this historical U11 source already has genuine li centre; do not add 2/log2.

D10-C02 input Q subset [1,N], |A|<=1, original reciprocal-totient bound <=8 log N and divisor prime count <=log N/log2, eventual log N>=1. Output norm of both corrections together <=8 log N |E0|+(8/log2)(log N)^2. Apply triangle and sum positive reciprocal-totient bounds. This includes q=1 and e=1. 

D10-C03 input C02, existing modulus-one prime mass log saving at A+1 and elementary log-power domination as in D9-C06. For every fixed A:Nat choose C>0 before N and actual cell; eventually correction <=(8C+1)N/log^A N uniformly. Exact constants from C02, not arbitrary rho.

D10-C04 input SingletonPrimeProductTransportP5.lean blob 47cf6378d0431a9fe228a9fc4bb4fadad23e9a4e, primeProductSignedError_singleton_eq; singletonWeight=1 at all labelled primes; existing D9-C07/C08 endpoint and small trim, U06/U07 and even N>2. Output norm sharp U11 PP minus the corresponding rank-one smooth PP with IDENTICAL A and Q <=17 N/log^A N using width N/log^(A+3) and actual admissible trim parameter. Reuse existing helpers rather than reprove. Private helper accessibility/import binding remains to be resolved in the design; no source edits now. Combined AP-to-smooth transport <=(8C+18) N/log^A N. This is source-level reduction with exact physical coefficient, not smooth distribution theorem. 

D10-C05 remaining: actual T winner-cell membership and frozen F043 mesh, factorability, uniform parameters and smooth rank-one signed error bound at the actual Q,A. Original H248 averaged semantics and endpoint limit are downstream and not claimed. If below-half BV applied, use actual exact restriction and B chosen before N; high part remains. No independent claim for original overlapping p2 sieve or all U11 policies.

## 6. Recover original switched U9 actual below-half analytic consumer

Historical CurrentChenUpsilon9PanAggregate.lean (same ref): currentChenUpsilon9PanRosserError_eq_active, currentChenUpsilon9_abs_panRosserError_le_MaxL_sum, exists_currentChenUpsilon9_panRosserError_budget. Inputs exact prefix-product coefficient |a(N,u)|<=1, product interval with lower exponent 97/250 and upper 309/500<2/3, Pan cutoff B fixed before epsilon,N, cap,z. Signed Rosser weight one-bounded, actual support q<=panModulusCutoff N B (strict R=Q+1); zero omitted terms. Existing theorem calls pinned liuMainPanCoprimeIntervalMaxL_boundedAggregate_log_saving 3, exact original coprime error and uniform residue maximum, derives for every reserve epsilon eventual |actual signed error|<=epsilon*singularNormalization N. No change to log-cube constant B, no arbitrary A at this fixed B inferred.

Historical CurrentChenUpsilon9FiniteMean.lean blob 6c9b6d927bafebe8802db789bae2254f9ebc7103, currentChenUpsilon9_upper_AP_sum_eq_main_errors and exists_currentChenUpsilon9_le_switched_density_main: actual density main mass minus signed coprime defect plus same signed Pan error, plus small-prime and unit costs in upper count. Historical CurrentChenUpsilon9SwitchedUpperDensity.lean blob bc5af0f447ecc692cc23a4c4bc0935080cd0d988, eventually_currentChenUpsilon9_switched_density_le_eight, uses same cap Q+1 and z=N^(1/5). No need to derive a new above-half F043 argument for this already source-paid below-half U9 consumer. Exact source found, production acceptance and whole switched family census still unverified. This is not a proof of all positive switched families, not a new completion of F043.

## 7. F041 provider boundary

Retrieved untruncated recursive tree of exact pinned upstream goldbach dependency 09b97db5764ade1246bfb77206baa1b124760958 (7,845 entries). Filename search for maass/kuznetsov/spectral/drappeau/pascadi/assing/blomer/sarnak/oldform/oldspace/eisenstein/cusp/selberg finds only Selberg sieve files, not the required actual same-family spectral module names. This is a filename inventory, not an exhaustive declaration/body scan or proof that no supplier exists in other archives. Round 9 four accepted conditional oldspace suppliers unchanged; actual complete spectral family and eight original ClassicalInputs field proof terms remain OPEN. Do not create unproved classical theorem instances or expand published external theorem bodies.

## 8. Actual finite regression and gate

Executed JS finite arithmetic regression in this round: all subsets of eight distinct small primes, 10 integer levels and 10 cuts, 25,600 upper Rosser split identity checks (including parity/empty tail/failing rough prefix); 1,910 full-square checks on active upper weights; 256 fixed-cut four-prime/remaining-small-divisor fibre cases. All passed. JS integers in these checks remain exactly representable; levels used finite small integers, test uses floating division for residual ratio, not a proof of real-level exactness. General identities above use exact finite arithmetic and order, not regression. No actual H248 census, no high critical joint moment proof, no F041 actual spectral proof terms. Both designs still OPEN; construction_ready=false. No Lean declarations, compilations, new kernel acceptances, new assumptions or final atom count.
