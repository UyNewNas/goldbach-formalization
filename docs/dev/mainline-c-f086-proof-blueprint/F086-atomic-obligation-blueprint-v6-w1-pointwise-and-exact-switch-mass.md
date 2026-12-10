# F086 V6 — W1 actual pointwise count, explicit finite error, exact coarse switched mass

Baseline 188d4075ae6e0d4a16610faa4c16ece6b18b8c1a. Design only. No Lean writes/builds. Preserve actual 70 actions, H248 generation history, K_W1=6.7633, K_W2=6.7619, n48 endpoint and original formula. Source b09e5791235ea2249ebc100db9d728251b276efa: proof-library/source/generalized-one-step-double-sieve.tex, same-new-level-double-sieve-route.tex, new-finite-double-sieve-recursion.tex, own-chen-table-insertion-chain-20261009.tex §3. Existing P5OriginalActionMassBound.W1Target, W1Anchor, W1Domain, W1FeedbackValue; P2EnhancedLiteralSieveError.literalCount_eq_markedQuotients and mem_literalCarrier_iff; P5U6ManuscriptCornerMass.eventually_corner_parent_scale_le_theta; P2SeedOmegaGlobalEnvelope.actual_buchstab_original_global_envelope. Source read, not independent kernel receipt.

## 1. W2 variable-kernel archive blocker

The exact original manifest verification/full-numerical-source-manifest.json names:
- certify_w2_variable_kernel_savings.py, 6756 bytes, SHA256 1d3293a6ae51e614bdc727f10491f38ce67d3939a0bc977e6cbdd3ef43e9bb31
- certify_w2_variable_kernel_savings.json, 11656 bytes, SHA256 ebeb242aaa1be7974baf819668c92041d6de213241e5a4389f225b5b6e09f89e
- certify_variable_kernel_finite_table.py, 5177 bytes, SHA256 468574d672c4621ff927a1b3d3e1c6f21058acc4cb218a9287a5c3c73fa44c0a
- certify_variable_kernel_finite_table.json, 37403 bytes, SHA256 87f0d0a7a5ee1552462449e669cf13d46ff78de88c258d094f697dc08a6ff951
- w2-variable-kernel-independent-review.tex, 8211 bytes, SHA256 ff0ceaf9b7d846a43fa8ada6176a6d0c369c60422b9337e67ce737cca1bfdf4b
- w2-variable-kernel-independent-replay.json, 26588 bytes, SHA256 8b674c1ed585d9aac9ca2333a1d98d4a4b74102561fe51c4fe1b6b5e9e1df0dc.
The files were not returned at proof-library/source/, verification/, verification/source/ (404 for the first four). README-20261010.md identifies the full evidence release https://github.com/UyNewNas/chen-imbalanced-semiprimes/releases/download/v2026.10.10/chen-numerical-evidence-20261010.zip; frozen README also identifies Zenodo 23755453 full 225601793-byte numerical supplement. Manifest hash is not a verified copy of file contents. Do not claim WS44 closed, do not replay full archive. Preserve original saved directed gain and original recost; read only exact required files if accessible. Since this blocks W2 only, independently derive W1 below.

## 2. Actual W1 arithmetic mother: no new analytic hypothesis

For i:Fin 7, j:Fin 10 use existing W1Target i=12/5+i/10, W1Anchor j=16/5+j/5. Thus 12/5<=s<=3<16/5<=s0<=5. Parent B>0, Q<=N, R=Q/B>1, X=N/B; define y=R^(1/s0), z=R^(1/s), y<z. Assume N even>=4, y>=N^eta with eta>0 fixed, y>=2; old primes above a fixed floor. Use the literal count (no old-mask restriction), then ordinary estimates must transport literal/source mask as in V4. The count carrier is markedQuotients N B; each positive n=(N-p)/B<=X is unique for p prime<N with B|N-p. For a|n define Q_a(c;n)=1_{a|n}1_{all prime factors of n/a >=c}; for n=1 use roughness vacuously.

For every squarefree n (including unit) prove exactly
 2Q_1(z;n) <= 2Q_1(y;n) - sum_{y<=q<z} Q_q(y;n)
       + sum_{y<=q1<q2<q3<z} Q_{q1*q2*q3}(q2;n).
All q are prime; each counted as one marked occurrence. Case n not y-rough: a small prime <y divides n, cannot be among selected primes, survives after dividing by selected prime product, and violates every quotient cutoff >=y. Every term zero.
Case n y-rough: write its distinct prime factors increasing. Let r be the number in [y,z). Then base at y=1, target at z=1 iff r=0. Singleton count exactly r: every such prime can be removed and quotient remains y-rough. For triple term squarefreeness implies the first and second selected primes are necessarily the first and second factors of n: every factor <q2 would otherwise remain in quotient; conversely choosing first two and any later factor in [y,z) leaves all quotient factors >=q2. When r<3 there is no triple, when r>=3 precisely r-2. Thus RHS=2-r+max(r-2,0). For r=0 equals 2, r=1 equals1, r>=2 equals0. This proves the exact inequality, not merely a citation to the Wu mother.

For nonsquarefree n not y-rough all terms are still zero. For nonsquarefree y-rough n, target<=base since z>y; triple term >=0. Thus failure of the inequality is at most the singleton count, <= number of distinct prime factors of n <= floor(1/eta) by n<=N and each prime>=N^eta. Every such n divisible by a square q^2 with q>=y. Count all integers n<=X with such q (no prime-output estimate needed): sum_{k>=ceil y} floor(X/k^2)<=X/(ceil y-1)<=2X/y. Integral comparison 1/k^2<=1/(k-1)-1/k for k>=2, telescope. Multiply by 1/eta. MarkedQuotients subset of these integers; injectivity from literalCount_eq_markedQuotients retains real labels.

Summing literal count gives, with L=literalCount,
 2L(N,B,z) <= 2L(N,B,y)
   - sum_{q in [y,z)} L(N,Bq,y)
   + sum_{ordered q1,q2,q3 in [y,z)} L(N,Bq1q2q3,q2)
   + (2/eta)*N/(B*N^eta).
No extra factorial, no restriction p coprime N implicit in pointwise algebra, no division by zero. Distinct old and new marks and source old mask are needed only on actual analytic use: apply existing literal/source comparison and trim for their explicit error, rather than requiring them in mother. For each fixed parent with positive L floor y<=R ensures B*N^eta<=N. Weight by sigma>=0, sum, and apply existing power_log_error_budget m=0 and Theta_lower to pay arbitrary eps*Theta. Choose threshold before labels and weights. Any literal/source adapter errors at the true cutoffs must be paid separately (V4, generic literal_base_difference, literal_single_difference, literal_word_difference or clean carrier); the square exception above only addresses repetition inside n. The positive triple may safely enlarge by dropping coprimality/squarefree restrictions; the negative singleton may only be lowered on a subset or by subtracting its proven mask error.

## 3. Exact switched mass for ALL 70 W1 actions

Use V5 WS01–08,WS27,WS35,WS41–42 with the literal W1 triple in the single band [1/s0,1/s), cutoff q2. The unit count <=R^(3/s) by ordered prime tuple product injective, so its ratio to X/log R <=log R R^(-(2-3/s)); 2-3/s>=3/4, uniformly negligible. For nonunit r, t=(alpha-u1-u2-u3)/u2 with u1<u2<u3<1/s. Since alpha>=2, t>=2s-3>=9/5. Set c=70893/125000. The exact rational margin c*(9/5)-1=13037/625000>0. Thus max(1/t,c)=c for every W1 triple (including t in [1.8,2)); the archived pointwise envelope integral is actually the constant-c integral for these 70 actions. This uses V5 separate elementary prime count for 1<=t<2 and uniform Buchstab for t>=2; not uniform roughCount through t=1. No assumption alpha=2 or monotonic omega.

By V5 I3(l,h) with l=1/s0,h=1/s,
 Ibar=c*((s0+s)*log(s0/s)-2*(s0-s)).
Fubini: integrate first and third slots to get log(v/l)log(h/v)/v^2, evaluate by integration by parts. This is the EXACT original uniform envelope, not an alternative coarser numerical model. Hence for actual fixed positive chart the positive U count bound is (K_W1/4*Ibar+o(1))*Theta. The shared U provider remains open; need prove its eligibility for the actual marked parent chart per V3/V5. Do not use compact third-only policy as a substitute. Existing eventual_corner_parent_scale_le_theta provides the K/4 normalization. The source action divides by two once, yielding K_W1*Ibar/8. No new integration grid is necessary to derive this identity.

## 4. Actual ordinary lower child and W1 base

Given parent fixed total Q=N^nu and residual L=nu-T, append q with exponent Lu where u in [1/s0,1/s]. Then L'=L(1-u), alpha'=(alpha-u)/(1-u)=1+(alpha-1)/(1-u)>=2, actual y=R^(1/s0) unchanged, child argument rho=s0(1-u). New q<=z<=N^chi and y<=q, 2u<=2/s<=5/6<1. Old full and selected remaining tests persist, new full test T+2Lu<nu; subsequent residual atoms checked by source merge lemma (not automatically licensed by bare prefix). In enhanced case retain the actual branch including third ceiling; in classical case use absolute BV. On rho<=2, count>=0 supplies ordinary lower multiplier a=0 and old h=0 (no illegal sieve). Else require the actual prior lower bound a(rho)+h_old(rho) on this child, with ordinary signed supplier and actual cutoff. The unchanged-prefix upper uses A(s0)-H_old(s0) at smaller cutoff y and same Q. Positive integral measure for the singleton is du/[u(1-u)] by actual log residual and reciprocal PNT as W2F19–21; lower integral on exact half-open domain or compact interior, with exhaustion. No assumption about h_old on a forbidden state.

For every fixed positive chart the finite comparison plus the above licences implies
 2 Phi_s <= [2(A(s0)-H_old(s0))
   - int_{1/s0}^{1/s}(a(s0(1-u))+h_old(s0(1-u)))du/(u(1-u))
   + K_W1/4*Ibar + o(1)]Theta.
Since A(s)=1 (2.4<=s<=3), actual W1 base
 J1=1-A(s0)+1/2*int a(rho)du/(u(1-u))-K_W1/8*Ibar.
Actual feedback H_old(s0)+1/2*int h_old(rho)du/(u(1-u)), exactly P5OriginalActionMassBound.W1FeedbackValue. At most 5>=rho and rho can be <2; original linear sieve a formula must be piecewise, not log of negative number. For 2<=rho<=4 the source a(rho)=log(rho-1); here rho<=s0-1<=4. Hence split integral at u*=1-2/s0:
 int_{1/s0}^{min(1/s,1-2/s0)} log(s0(1-u)-1)du/(u(1-u)); upper endpoint>=lower because s0>=16/5>3, s<s0. On remaining interval a=0. At s0∈[3.2,5], A(s0)=1+int_2^{s0-1}log(v-1)dv/v by ordinary differential identity (external/ordinary source input to bind). Therefore J1 equals minus that correction plus half the singleton integral minus exact K/8*Ibar. No numerical recomputation of saved 70 bases required; bind directed saved certificates at actual K=6.7633 and exact expression. The original target cell with right endpoint<=s receives candidate by smaller-cutoff comparison, all targets <=3 so A=1. If candidate<0 use independent ordinary zero defect; alternatives combined by max, not added.

## 5. Atomic order and status

| ID | Direct inputs | Single output |
|---|---|---|
| W1F01 | Fin7,Fin10 literal definitions | exact ranges and y<z |
| W1F02 | n not y-rough, selected primes>=y | all count terms vanish |
| W1F03 | squarefree y-rough n, r defined | base indicators, singleton count r |
| W1F04 | squarefree sorted factors, q2 actual cutoff | triple count max(r-2,0) by first-two uniqueness |
| W1F05 | W1F02–04, r=0,1,>=2 | pointwise inequality |
| W1F06 | arbitrary y-rough n<=N, fixed floor, target<=base | failure at most 1/eta |
| W1F07 | nonsquarefree => q^2|n, y>=2 | integer exception count <=2X/y by telescoping |
| W1F08 | literalCount_eq_markedQuotients, W1F05–07 | exact finite literal W1 inequality + explicit exception |
| W1F09 | nonnegative labels, Theta_lower, power_log_error_budget m=0 | weighted error <=eps Theta |
| W1F10 | triple bands, canonical suffix, fixed floor and V5 label transport | actual U family (chart gate still requires concrete binding) |
| W1F11 | ordered triple product injective, alpha>=2,s>=12/5 | unit mass o(X/log R) |
| W1F12 | true t, u_i<=1/s | t>=2s-3>=9/5 |
| W1F13 | c*(9/5)>1, V5 nonunit branches | exact constant envelope |
| W1F14 | V5 I3 and two log fibres | exact Ibar |
| W1F15 | W1F10–14, V3 U, V5 normalization | actual triple count, open shared U |
| W1F16 | actual q and L, ceiling, old tests | child L',alpha', cutoff, rho and 2u<1 |
| W1F17 | actual signed residual supplier, merge and prior defects | ordinary upper and lower licences, open shared analytic proof |
| W1F18 | W2F19–21, compact lower exhaustion, W1F17 | actual singleton integral, open reciprocal/ordinary binding |
| W1F19 | W1F09,15,18, literal/source payment | exact sign assembly and division by 2 |
| W1F20 | ordinary A/a identities and W1F14 | original J1 piecewise analytic base |
| W1F21 | exact saved K=6.7633 directed base, old generation feedback and right-endpoint transfer | actual W1 cell write, certificate binding open |

No new numerical run or Lean proof. 21 nodes describe one reusable mathematical path, not 70 implementations. Before: W1 mother/mass unexpanded and WS44 witness unavailable. After: concrete literal W1 mother proof, explicit square error, exact all-70 switched envelope and piecewise original base, plus archive location and exact expected hashes. Remaining actual suppliers W1F15/17/18/21, W2 WS44/42 and ordinary terms, Buchstab, seed, generation induction, n48 and jointAP. S1 and original F086 OPEN; construction LOCKED. Zero new accepted Lean nodes and zero closed formulas. No new generic theorem framework; use existing source count lemmas and exact consumer.
