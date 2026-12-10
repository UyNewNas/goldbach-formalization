# F086 v1 — fallback density/cap screen and independent factor partition obstruction

Baseline f932a42311541c8a0a207beaaea7694a7cb3adb0. DESIGN ONLY, no Lean modifications, no new axioms or proof receipts. Preserve frozen F086, K0=67619/10000, savedU1011, actual marked sources. The candidate below is a legal parameter instance of the HISTORICAL fallback terminal, not the frozen full upper tree, and is rejected at the universal Medium licence test. Do not adopt the candidate or change coefficients.

## 1. Actual supplier and original numerical boundary

* P5ZU1011OriginalCountIntegral.lean b417d4701707b1919219e387e450d6bf5a5e32aa: exists_S1_joint_count_le_saved takes e,h,precision,m, requires e<=1/384, 0<precision<=2e; separate same-Q/rho physical density <=K0 and signedAP bound. The ordinary beta is a DIFFERENT witness.
* P4ASameRhoCompact.lean 8b0006fc43318ff8bc6167d0f926483cc3d0316a: baselineLimit, tendsto_baseline, tendsto_full_density, physical_density_finite_identity, projectionDefect_nonpos. The physical endpoint is an UPPER bound; the full raw density limit cannot be used as a lower bound for attached density without an additional projection error estimate.
* P4ACompactConstrainedPrecisionEndpoint.lean 712d144c30023074247bbe221db0eae2aeef0345: exists_attached_physical_density_endpoint_with_precision_max accepts ANY positive precision ceiling after e,h,m have been fixed. Returns one same coefficient with density <=(baselineLimit+actualExtendedThirdCompactCellFunctional+eta)*S/log N. P4ACompactPhysicalDensityEndpoint e708ae2c66eff398b65b3190215b45bf8e117504. All are source identities, not accepted objects.
* ActualExtendedThirdCompactUpperRho.lean f163c5ad9aa686b47df814d292699c5aedf6f7dd: actualExtendedThirdCompactUpperPolicy_empty_cells, actualExtendedThirdCompactRho_empty_cells; ActualExtendedThirdInitialCutoff.lean 083fa3ffb56b50fd6a0d6ae69009a53e27e02f05: actualExtendedThirdInitialStopExponent, exact floor/prime cutoff, actualExtendedThirdInitialPolicy_eq_actualPlus; ActualExtendedThirdCompactCellCutoff.lean f2fc2316025f891ca0270ff1c667dc67e0588959: actualExtendedThirdCompactCells filter, kernel equals sum over cells; ActualExtendedThirdDyadicCoverage.lean 33f6214cb28057cae3916481ff89155ec33294fa: lo/hi bounds.
* P4ACompactCoefficientSupportExponent.lean 95550b1ce360f6265042cec0a7efef94a25a8861: exact cap exponent 299/500-2e+precision.
* Frozen paper b09e5791235ea2249ebc100db9d728251b276efa, manuscript-body.tex §positive upper, lines 484–512 and verification/data/global-selected-numeric-completion-20261010.json blob 34c8bb0facc3e24597c09d6b2e410e63c344ef5e. K=6.7617368 uses four base terms MINUS 22 selected savings. Not a certificate for third-only compact policy. K0-K=0.0001632. Actual compact numerical lower/upper in verification/data/numerical-third-compact-independent-full-20261010.json blob f07bbab24fc218215b187f8698d724d356b6b973 (lower~0.0889086, upper~0.1196026, for ideal z>=.01, not arbitrary finite e,h,m). For an ideal third-only raw limit, 4/Theta+0.0889086>K0, provided exact integral identification and enclosure proof; no inference that attached density violates K0. Thus a full22 endpoint must not be pasted onto historical compact rho, and blindly shrinking all parameters toward the ideal third correction is not a density upper proof.

## 2. Fixed parameter candidate: density and total cap pass mathematically

Screen a legal instance e=1/1000, h=19/96, m=12, lambda=Theta-2e=149/250. Set attachment precision epsilonMax=1/10000, density reserve etaD=1/100. Keep ALL initial Rosser prefix tests. Since every cell lo2<19/96, compactCells is empty by exact filter. All higher active-cell corrections vanish; the literal policy equals initial policy. This is a parameter choice of existing source, not a new sieve or a proof of the frozen upper tree. Do not use it if original terminal needs the full original upper rho globally; even historical S1 candidate fails section 3.

For ordinary upper normalized factor Fbar=F/(2 exp gamma), original standard differential-delay formula at 3<=s<=4 gives
 s Fbar(s)=1+integral_3^s log(t-2)/(t-1) dt.
This follows from (s Fbar)'=fbar(s-1), fbar(v)=log(v-1)/v for 2<=v<=3 and 3 Fbar(3)=1. Bind to exact pinned Suzuki factor definitions (ActualRosserUpperGeneralLimit imports the normalized supplier; exact differential-delay declaration/receipt not yet inspected). For 3<=t<=s<=31/10, log(t-2)<=t-3 and t-1>=2. Hence s Fbar(s)<=1+(s-3)^2/4<=401/400. No numerical integration needed.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P08.FD01 | fixed e=1/1000,h=19/96,m=12 | e>0,e<=1/384,h>0 |
| P08.FD02 | literal dyadic step | step=19/393216<=e/2 |
| P08.FD03 | lo2=step*j_2, j_2<2^12 | lo2<h for every cell |
| P08.FD04 | FD03, exact compactCells filter | compactCells=empty |
| P08.FD05 | FD04, actualExtendedThirdCompactUpperPolicy_empty_cells | literal policy=initial policy for every N/history |
| P08.FD06 | FD04, compactCellKernel_eq_sum_cells | compactCellKernel=0 |
| P08.FD07 | FD06, definition compactCellFunctional | integral=0 |
| P08.FD08 | literal initialStopExponent floor, FD01–02 | z0=76247/393216 exactly; floor((19/96-4/1000)/step)=4013 |
| P08.FD09 | FD01, lambda=299/500-2e | lambda=149/250 |
| P08.FD10 | FD08–09 | s=lambda/z0=29294592/9530875 in [3,31/10], rational comparison |
| P08.FD11 | pinned standard upper differential-delay identity, lower formula on [2,3], Fbar(3)=1 | integral formula for s Fbar(s); exact source type/receipt open |
| P08.FD12 | FD10, log(1+v)<=v for v>=0 | log(t-2)<=t-3 on [3,s] |
| P08.FD13 | FD12,t-1>=2, nonnegative log | log(t-2)/(t-1)<=(t-3)/2 |
| P08.FD14 | FD13, integral monotone and elementary primitive | integral<= (s-3)^2/4<=1/400 |
| P08.FD15 | FD11,FD14 | s Fbar(s)<=401/400 |
| P08.FD16 | baselineLimit definition, FD09–10,FD15 | baselineLimit=4 Fbar(s)/z0<=4*(401/400)/lambda=2005/298 |
| P08.FD17 | FD16, literal K0=67619/10000 | K0-2005/298=50231/1490000>1/100 |
| P08.FD18 | FD01–02,etaD=1/100>0,epsilonMax=1/10000>0, exists_attached_physical_density_endpoint_with_precision_max | one epsilon in (0,epsilonMax), eventual density <=(baselineLimit+compactCellFunctional+etaD)*S/log N, same Q/rho |
| P08.FD19 | FD07,FD16–18,S/log N>0 | density<=K0*S/log N with unchanged K0, conditional on FD11 supplier and verified existing proof DAG |
| P08.FD20 | FD18,epsilonMax<2e | legal precision<=2e; same source pointwise majorant |
| P08.FD21 | FD09,FD18,attachedUpperCoefficient_ne_zero_lt_theta stronger root_add_epsilon | q<N^(lambda+epsilon)<N^(5961/10000) |
| P08.FD22 | FD21,153/256 comparison | positive exponent slack 153/256-5961/10000=249/160000 |
| P08.FD23 | FD22,strictly smaller kappa0,box/beta inflation chosen within slack | possible local COMPLETE support cap strictly below 153/256; only a total-cap test, NOT factorability |

Numerical arithmetic independently computed by exact Fraction; no proof object. FD11 is original ordinary sieve formula, not a new analytic hypothesis. FD19 is a valid design of historical density supplier with ample margin if source prerequisites are accepted. It does not use the full22 K endpoint or claim raw compact lower bound transfers to attachment.

## 3. Reject candidate: explicit independent universal Medium partition obstruction

Even cap-compliant q can fail. Choose eight decreasing positive prime exponents with denominator 10000:
 (1376,1184,1133,1113,327,276,154,1)/10000.
Set N=2^j, take one prime in a sufficiently narrow fixed exponent interval around each listed value (PNT, intervals disjoint and above 2). Let q product. At nominal exponents r=8, q exponent t=5564/10000; first exponent .1376<z0. The successive odd Rosser cube exponents are .4128,.5959,.5787,.5871, all strictly below lambda=.596. Even steps retained. All primes below the literal stop and original rough cutoff, and above w=N^(epsilon^2) for ALL selected epsilon<1/10000. Hence retained squarefree q with even rough rank; coefficient at q equals +1 with small factor 1, by FirstExitValidSelection, actual upper policy bridge, ordinary small plus(1)=1 and unique split. This is the same elementary membership chain FX03–12, with FD05 instead of the inactive-third ancestor check. Need exact source support and coefficient receipts before formal claim.

Fix local scale x=N and medium length U=N^(9/100); this length lies in the original local medium window for the positive sufficiently small zeta chosen previously. For arbitrary factorization q=q1 q2 q3, each distinct prime goes into one of the three factors. Write exponent sums a,b,c, so a+b+c=t. Use even the relaxed gates with sigma=0:
 a<=u, 2u+b+2c<=1, theta+u+a+5b+2c<=2, u=.09,theta=7/32.
Since the first four exponents all exceed u, a can contain only the four small slots, whose total S=.0758. Rewrite gate2 as b>=2t+2u-1-2a=.2928-2a. Rewrite gate3 as b<=(2-theta-u+a-2t)/3. If b contains at most one large slot, b<=.1376+S-a=.2134-a, forcing a>=.0794>S. If b contains at least two large slots, b>=.1113+.1133=.2246, but b<= (2-theta-u+S-2t)/3=2617/12000≈.2180833333. Thus impossible. This proof is by just two exhaustive cases, not enumeration of 6561 assignments. Strict gaps survive fixed sufficiently narrow exponent intervals and O(1/log N) length comparisons (actual q_i<=2Q_i for the dyadic lower length). The fourth gate and positive sigma only further restrict the class.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P08.FP01 | eight nominal rational exponents | strict descending, min .0001>epsilonMax², max .1376<z0; sum t=.5564 |
| P08.FP02 | FP01,lambda=.596 | four odd prefix cube exponents .4128,.5959,.5787,.5871<lambda |
| P08.FP03 | FP01–02,strict gaps,PNT,N=2^j | choose actual distinct odd primes in disjoint fixed sufficiently narrow log intervals; all support/cube inequalities persist |
| P08.FP04 | FP03,FD05,actual first-stop prime iff,ordinary Rosser prefix iff | all selected odd prefixes admitted and even retained; FirstExitValidSelection |
| P08.FP05 | FP04, actual finite bridge, even rank and squarefree | rough coefficient=+1 and retained modulus |
| P08.FP06 | FP05,small factor 1 in support,plus(1)=1,unique split | attached rho(q)=1, no cancellation; exact original historical coefficient |
| P08.FP07 | FP01, q squarefree, q=q1 q2 q3 | unique disjoint assignment of prime slots, a+b+c=t at nominal exponents |
| P08.FP08 | u=.09,first relaxed gate a<=u | a contains none of first 4 large slots; a<=S=.0758 |
| P08.FP09 | gate2,a+b+c=t | b>=.2928-2a |
| P08.FP10 | gate3,a+b+c=t,theta=7/32 | b<=(2-theta-u+a-2t)/3 |
| P08.FP11 | b contains <=1 large slot, FP08 | b<=.1376+(S-a)=.2134-a (remaining small mass bound) |
| P08.FP12 | FP09,FP11 | a>=.0794>.0758, contradiction |
| P08.FP13 | b contains >=2 large slots | b>=.2246 (sum two smallest large exponents) |
| P08.FP14 | FP08,FP10 | b<=2617/12000<.2246, contradiction |
| P08.FP15 | FP12,FP14,exhaustive cases | no nominal assignment satisfies first three relaxed gates |
| P08.FP16 | FP15,finite assignments,continuous affine gate forms and positive strict violation, dyadic factors<=2Q_i | there is fixed small positive width and common threshold such that all actual nearby prime moduli also fail; explicitly pay 3*log(2)/log N lengths with gate-specific coefficients |
| P08.FP17 | FP03,FP06, t=.5564>1/2, q scales | cannot enter below-half classical portion either; not resolved by total-cap FC11 |
| P08.FP18 | FP16–17, same q coefficient, universal whole-box condition for every medium length | reject this specific parameter candidate for existing PP insertion; not a counterexample to F086 or any alternative actual analytic estimate |

Scope FP18: The original insertion requires licence for EVERY medium length. This argument refutes that universal property at one length. It does NOT assert that a specific actual fallback chart forces the exact length .09, nor rule out a different original-scope compiler or an alternative proved analytic decomposition that uses narrower chart-specific licences. Original frozen full tree is not this candidate, and no full-policy counterexample follows automatically.

## 4. Decision and remaining work

Stop candidate e=1/1000,h=rho,m=12. It passes the necessary numerical density/cap screens, fails the actual partition screen. Do not compile FD01–23/FP01–18 as proof production, do not change F086 or historical coefficient, do not claim global impossibility. Future candidates must test exact factorability BEFORE costly density/certificate reconstruction. Original full upper tree (22 gains, 87 final domains) remains distinct: audit its actual high-rank licence including inactive history versus Theta complete cap; no reuse of K0 onto a different coefficient. A possible original-scope route is direct actual full-upper positive product supplier with generic finite majorant/density/signedPP transfer to fallback count, but it must prove exact same-Q/rho licences and all required dependencies; cannot take (PP) as new axiom. Another is chart-specific selected medium role if actual chart has a licensed slot; must prove coverage, not select favourable length after seeing summation variables. P15.M14 real shared spectral estimate, actual H248, n48 endpoint remain open. DESIGN_OPEN / construction LOCKED. This round discharges no formula acceptance.
