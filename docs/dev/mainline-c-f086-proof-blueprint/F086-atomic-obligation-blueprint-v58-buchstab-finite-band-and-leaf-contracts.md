# F086 V58 — finite-band Buchstab proof transport and exact singleton/leaf contracts

Baseline V57 794c6ac108586c1945eb046b05e8508d840f5b2d. DESIGN ONLY. Original target and same-Q marked paths, ALL16/H248/n48/K0/B48 unchanged. No Lean edit, build, dependency revision change or numerical replay.

## 1. Pinned dependency audit

lakefile.toml and lake-manifest.json pin subfish-zhou/goldbach-lean at 09b97db5764ade1246bfb77206baa1b124760958. Read its actual MathlibNt/SieveTheory/LiLiuPrereqBuchstabUniform.lean, LiLiuPrereqBuchstabBands.lean, LiLiuPrereqBuchstabUniformAbel.lean. Existing roughCount_uniform_buchstab requires u in Icc u0 100; roughCount_buchstab_band_error has k<=100 and Abel slope bound uses 102. Thus arbitrary compact endpoint was NOT available as-is. NonunitRoughUniformCore path in pinned repo returned 404; local P5U6ManuscriptSwitchedMass shows existing small_upper/exists_primePi_upper/nonunit_empty calls; do not claim upstream file separately inspected. Need local proof transport using the pinned actual primitive declarations (no modification of pinned dependency).

## 2. Fixed band adequate for all original descendants

a_i=417/(5000*5^i), eta_i=a_i/(227/50). For depth 4, eta_4=417/14187500, reciprocal 14187500/417<34023. Set K=34023 (or any fixed integer >=max(2,ceil(1/eta_4))). All original corner and switched rough arguments X<=N and z>=N^eta_i yield log X/log z<=1/eta_i<=K when X>=z>1. This K is a mathematical parameter, NOT 34023 proof files or numerical rows. Prove general finite K by induction; instantiate once. Preserve old original estimates at K=100 where used.

## 3. Exact proof blueprint for K-band Buchstab, using original proof

Source names below refer to pinned repo. Reimplement only necessary parameterized variants locally; private helpers may need their small proofs reproduced from source, not imported as public declarations. The following is mathematical derivation, not a compiled Lean proof. Check actual exported symbols and any private helpers in implementation.

B01 inputs K:Nat>=2, x,y,t real, primeErrorStart<=y, y^2<=x, t in [y,sqrt x], log x/log y<=K. Derive 1<=log t, 1<=v=log x/log t-1, log x/log t<=K by positive log monotonicity, as in kernel_range/kernel_parameter_le. Old constant 100 not used.

B02 write actual kernel f=x/(t log t)*buchstab(v), its actual slope g=-x/(t^2 log t)*[(1+1/log t)*buchstab(v)+(log x/log t)/log t * buchstabSlope(v)]. Source abs_buchstabPrimeKernelSlope_le uses global 0<=buchstab(v)<=1 and |buchstabSlope(v)|<=1. Thus first bracket term abs<=2, second abs<=K by 1/log t<=1 and nonnegative log ratio. Triangle gives |g|<= (K+2)x/(t^2 log t); |f|<=x/(t log t) unchanged. Inputs exactly same as source except K replaces 100. Output derivative bound.

B03 continuous majorant on compact interval, measurable slope (existing measurable_buchstabPrimeKernelSlope), hence integrableOn via mono'. Actual derivative away from t=exp(log x/3) from original kernel_hasDerivAt_on_band, continuity unchanged. Apply original generic prime_abel_log_error_le A=K+2 with exact f,g. Gives error <=(K+4)*primeErrorEnvelope(y)*x/log y + x/log^2 y. Bound by (K+4)*(primeErrorEnvelope(y)+1/log y)*x/log y (K>=2). Original integral equality mul_integral_buchstab_log_kernel_sqrt unchanged, using original recurrence. Endpoint correction Ioc->Ico: two endpoint absolute contributions <=x/log^2 y, same proof kernel_endpoint_le, giving (K+6)*(primeErrorEnvelope(y)+1/log y)*x/log y = (K+6)*buchstabRemainder(y)*x/log y (check definitional equality from source as existing band proof). Keep all endpoints.

B04 for fixed K use C_j=(K+112)*8^j. For any integer 0<=j<=K, primeErrorStart<=y<=x<=y^j prove
 |roughCount x y - x*buchstab(log x/log y)/log y| <= C_j*(buchstabRemainder(y)*x/log y+y/log y).
 Induct j, generalizing x,y. Base j=0 or x<=y^2: source roughCount_base_band_error with original constant 112*8^j <= C_j (private helper reproduce if necessary). Else x>y^2. Source roughCount_buchstab_sqrt splits at sqrt x and subproblems (x/p,p). Source buchstab_subproblem_band supplies x/p<=p^(j-1), p>=primeErrorStart, p<=x/p. Apply IH to each actual summand, then sum_buchstabRemainder_errors_le gives <=7*C_(j-1)*R(y)*x/log y. Terminal roughCount_sqrt_error_le gives <=5*R(y)*x/log y. B03 prime kernel <=(K+6)*R(y)*x/log y, since log x/log y<=j<=K. Sum absolute via exact main decomposition. Total <=(7*C_(j-1)+K+11)*R(y)*x/log y <=C_j*R(y)*x/log y because C_(j-1)>=K+112>K+11. Add nonnegative y/log y term. This is the identical original induction with larger constant, no new analytic principle. No 34023 unrolled cases.

B05 relative form at j=K: 1<=u=log x/log y, original one_half_le_buchstab and positivity imply main >=x/(2 log y)>0. Divide B04 by main, get <=2*C_K*(R(y)+y/x). Exact same proof of roughCount_relative_band_error.

B06 set y=x^(1/u), 1<u0<=u<=K. Then y>=x^(1/K), y<=x, x=y^u<=y^K; log ratio u. For x large x^(1/K)>=primeErrorStart. R antitone gives R(y)<=R(x^(1/K)); y/x<=x^(1/u0-1). Uniform error <=2*C_K*[R(x^(1/K))+x^(1/u0-1)] ->0 by original tendsto_buchstabRemainder and positive/negative power limits. Threshold before x,u. Thus original uniform theorem with upper endpoint K. This is a complete finite-band mathematical derivation; source compilation and exact imported namespace/private helper visibility not checked.

B07 corner: u0=2, tolerance epsilon/omegaCap; apply B06 and global omega cap to get original corner upper. Nonunit: for X<z, use original nonunit_empty; for z<=X and u<=3/2, original small_upper plus prime upper; for u>3/2 use B06 with u0=3/2 and tolerance tau, roughCount bound (1+tau)buchstab(u)X/log z <=(buchstab(u)+tau)X/log z since buchstab<=1. Threshold common through z>=N^eta_i. Preserve X=z boundary. This binds V57 local roughness design modulo existing small-range declarations and local generalized implementation. No new numerical certificate.

## 4. Singleton contracts now verified

Read ImbalancedChen/P2EnhancedSingletonCommonBetaWindows.lean: exists_singleton_common_beta_log_child_lower has arbitrary eta>0, delta>0, epsilonMax>0, beta<min(1/8,epsilonMax), beta^2<=eta. Uniform N,d,cap,z,R,s with floor N^eta<=z, d<=N, R in (1,N], log ratio s in [2,4]. Output exact logarithmic main + singletonCommonBetaRemainder <= native count. Use eta=min_i a_i/(2*(227/50)), epsilonMax=153/256-ell>0, actual cap N and actual cutoffs. No new beta existence proof.
Read ImbalancedChen/P2EnhancedSingletonCommonBetaShort.lean: common_beta_short_marked_singleton_log_saving_on_windows generic iota,rank,eta>0, W>=0,U>0; common threshold before N and E; accepts arbitrary per-label Q,windows,z, base product B, weights and slots, requires slot injection, product equality, prime, coprime N, floor and prime-window coprime B*N. V55 I01–I05 and N01–N03 provide these exactly for fixed path/rank; take cap=N,W=1,U=3 and eta as above. Output |short actual AP|<=C N/log^3 N, original payment. No need to generalize this theorem or substitute fixed root slots. Long remainder still untouched.

## 5. Leaf full comparison verified

Read P5ZU1011OriginalSameQSeedFeedbackCounts.lean eventually_seed_literal_feedback_and_mass proof, which already constructs exact hclean:
5*literalCount N b (cutoff Q b (11/5)) <= manuscriptWSeedChildTwentyOne N b Q + epsilon*Theta N Q {b} (fun _=>1)
BEFORE applying seed_twentyOne_feedback_split. Extract precisely that prefix as a local lemma, amin=a4, original twentyOne_manuscript_comparison_on_labels eta=amin/(227/50), Unit label, weight1, all prime divisors above actual cutoff. This is not inferred from a feedback inequality or artificial zero extracted mass. Sum over fixed path, actual full-window seed cost. V57 leaf negative outer at full z, ordinary and moving full pair windows (not retained complements), anchors/corner/tail unchanged. Exact full-window count identities and long signed provider still need verification, so D09 not closed. Common beta and short parts already have checked interface.

## 6. Status

Buchstab finite-band mathematical derivation explicit; singleton generic contracts source-verified; leaf comparison prefix source-verified. V54–V57 local routes strengthened, not kernel-accepted. Remaining: exact full-window leaf signed adapters; actual F023/F037 same-rho density and F041/F043 selected/ordinary/PP signed estimates at required marked ranks and original gates; other H248 states and B48 actual certificate. In particular generic short/compact producer never implies long signed closure. No claim all design atoms complete. design_complete=false, construction_ready=false, kernel_accepted=false.
