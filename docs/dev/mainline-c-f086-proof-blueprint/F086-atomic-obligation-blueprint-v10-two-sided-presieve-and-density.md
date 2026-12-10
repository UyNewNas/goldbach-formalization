# F086 V10 — actual two-sided finite sieve, sign-reversed attachment, density payment

Baseline cd7c2bd2d323e9eb4fbbce8940ee9831d4639ba7. Design only; no Lean writes, builds or large numerical runs. Preserve F086 original scope, same real marked charts, H248 and exact n48. This closes mathematical finite algebra of SP11 and main-term direction in SP23, not the exact modified-weight whole-box factorization or signed PP. The alternative direct presieved Rosser construction below must be licensed on the actual manuscript atoms before claiming it implements SP11; do not silently identify it with Lichtman 2021 modified weights.

## 1. Actual reusable source declarations

Working branch inspected:
- OrdinaryRosserFirstExitPolicy.lean 3e1d8b7d0b329ddb6f22876fcc328828702b885f: ordinaryParityRosserRetainedModuli_eq, firstExitRetainedCoefficient_ordinaryParityRosser, firstExitRetainedCoefficient_ordinaryParityRosser_eq_actualPlus, ..._eq_actualMinus. The lower equivalence requires all carrier primes <R (true when z<=sqrt R, R>1). Carrier order is decreasing, selected prefix representation increasing.
- ActualSmallRosser.lean: actualSmallRosser_sandwich_nat, actualSmallRosser_sandwich, actualSmallRosserMinus_abs_le_one, ..._active and plus analogues.
- FirstExitPresieveProjection.lean 7882597397f241daa195ea29e11e2f447c4a8b85: both firstExitPresieveProjection_upper_of_even_retained and firstExitPresieveProjection_lower_of_odd_retained; evenFirstExitPolicy and evenFirstExitRetainedPolynomial_presieveProjection. The names refer to parity of EXIT: even first exits give lower sieve, odd exits upper.
- FirstExitGenericModuli.lean: firstExitRetainedCoefficient_abs_le_one, squarefree, primeFactors_mem and exact polynomial reindex.
- SmallRoughAttachment.lean: smallRoughRho, exact pair divisor sum, unique factorization, coefficient bound; strictly small primes <w, rough primes >=w.
- SignSensitiveAttachment.lean: signAttachedValue, productTarget_le_signSensitiveAttachment, upper-oriented algebra. SmallRoughDensityError.lean 1765ebb92497277a04c8a185b63b611821023f2d: physicalDensitySum_smallRoughRho_error. Reuse by negating the ROUGH coefficient as explained below (not negating an upper sieve to get lower).
- ActualSmallRosserDensity.lean: exists_actualSmallRosser_density_sandwich; exact beta small weights, common constants and thresholds.
- ActualRosserLowerThreshold.lean 1cb34d8752403c82c378be9b1fb99824aa359d3c: exists_actualSmallRosserMinusDensity_lower_threshold for every fixed u>0,s>=2, eta>0. It is a directed lower threshold, no need prove full lower convergence. ActualRosserUpperGeneralLimit has the genuine upper limit.
- P5OriginalJointPresievedNativeReduction.lean and P5OriginalOrdinaryPresievedDensityComparison: actual four-prefix UPPER attachment and density transfer; don't apply upper-only theorem to lower descendants. No independent compiler receipts inspected in this round.

## 2. Exact finite lower presieve with actual weight

Fix chart and R>1,z<=sqrt R (s>=2), 2<w<=z, cap>=z. Carrier of all primes p<z not dividing N is split disjointly into rough P_r=[w,z), small P_s=[2,w), all in decreasing order. Let c^+ be firstExitRetainedCoefficient (ordinaryParityRosserPolicy false R) on P_r, c^- be the same with lower=true on P_r. These are separately actual Rosser plus/minus, not negatives of each other. Each is supported on squarefree divisors of product P_r, |c|<=1. The exact pointwise Rosser sandwich for P_r follows by specializing the existing first-exit/ordinary equivalence or the actual SmallRosser finite sandwich on that carrier, with R>1 and each prime<R. Need bind general Finset version, since actualSmallRosser_sandwich has a specific full prime carrier. Denote I_s,I_r the corresponding coprime indicators of n, U_r=sum c^+(d)1_{d|n}, L_r=sum c^-(d)1_{d|n}. Then L_r<=I_r<=U_r, I_s>=0. Let beta^-,beta^+ be the existing actualSmallRosserMinus/Plus on P_s with B>=w,B>1, divisor sums B_-,B_+, and B_-<=I_s<=B_+.

For an actual LOWER rough coefficient c, define attached lower term
 a_-(c)=c*B_- if c>=0, c*B_+ if c<0.
For each c, a_-(c)<=c*I_s: positive branch multiply lower inequality, negative branch reverse upper inequality. Exact identity a_-(c)=-signAttachedValue(-c,B_-,B_+), including c=0. Therefore
 sum_{d|n} a_-(c^-(d)) <= I_s*L_r <= I_s*I_r.
This gives the actual lower divisor sum. Upper term as existing:
 I_s*I_r <= I_s*U_r <= sum_{d|n} signAttachedValue(c^+(d),B_-,B_+).
Define physical lower rho by pair multiplication c^-(d)*beta^sign(e) with positive c chooses beta^-, negative beta^+. It equals -smallRoughRho(small,rough,-c^-,beta^-,beta^+); upper is existing positive orientation. The negative sign is an ALgebraic reuse for attachment only: c^- is already a genuine lower Rosser rough weight. Unique small/rough factorization gives |rho^±|<=1, squarefree, coprime N, same product coefficient in finite count/main/PP, no extra multiplicity. Use existing smallRoughPairDivisorSum_eq_physicalDivisorSum and finite sum_neg_distrib rather than duplicate all attachment infrastructure. Lower divisor sum need not be nonnegative; do not take abs, truncate its coefficients, or require lower count nonnegative termwise. For exact old-mark count multiply by nonnegative weights and push forward as SP01–02. For p excluded at centre use true arithmetic identity and actual signed centre payment.

## 3. Density direction via first-exit projection

With h(p)=1/(p-1) for p in actual carrier (all p>=3 as N even), 0<=h<=1. Let V_s=prod_{P_s}(1-h), V_r=prod_{P_r}(1-h), V_z=V_s V_r, all positive. Let M_full^± be full ordinary Rosser reciprocal-totient densities at R on P_r++P_s; M_r^± rough densities c^±. Exact polynomial identity + projection:
 M_full^- <= V_s M_r^-,
 V_s M_r^+ <= M_full^+.
First relation from evenFirstExitRetainedPolynomial_presieveProjection; second odd analog; attach correct actual ordinary parity weight with lower prime<R. The full lower direction is crucial: the ideal rough projection does not LOSE the ordinary lower main term.

Let beta main terms lo,hi from actualSmallRosserMinusDensity/PlusDensity; V_s(1-E)<=lo<=V_s<=hi<=V_s(1+E). For rho^- reuse physicalDensitySum_smallRoughRho_error with rough coefficient -c^- and negate:
 0<=V_s M_r^- - M_att^- <= V_s E * sum_{d rough}|c^-(d)|/phi(d).
For rho^+ same upper error. Combine projection:
 M_att^- >= M_full^- - E V_s A_r^-,
 M_att^+ <= M_full^+ + E V_s A_r^+.
Here A_r^± is ABSOLUTE rough density, not signed M_r^± (which may be negative). Same actual attached rho used in count and mean and PP. Do not assume equality of full and presieved coefficient; these are directed bounds only.

## 4. Quantitative beta error and residual level payment

By squarefree, |c|<=1,
 A_r^± <= prod_{p in P_r}(1+1/(p-1)).
Therefore
 V_s A_r^± / V_z <= prod_{p in P_r} p/(p-2).
To bound uniformly in N, deleting p|N only reduces this positive product. For p>=3,
 p/(p-2)=(1-1/p)^(-2)*(1+1/(p(p-2))).
Identity check (p-1)^2/(p(p-2))=1+1/(p(p-2)); product of correction factors <=exp(sum_{k>=3}1/(k(k-2)))=exp(3/4) (telescoping 1/2[1/(k-2)-1/k]). Standard Mertens prime product gives, for large w,z>=w, ratio of products over [w,z) <=C*(log z/log w)^2. Can reuse dimension-one local product bound directly if it gives the same exponent; inspect P5OriginalOrdinaryPresievedDensityComparison for exact current supplier. Thus with w=N^(nu0*b^2), B=N^(nu0*b), z=N^u, fixed nu0,u>0, small beta precision b>0:
 V_s E A_r / V_z <= C' E*(u/(nu0*b^2))^2.
Existing E=actualSmallRosserDensityError(C,K,N^nu0,b)=C*(exp(-1/b)+exp(sqrt K-1/b)*(b nu0 log N)^(-1/3)).
For each requested e>0 choose b sufficiently small, before N, so exp(-1/b)*b^-4 times fixed constants <e/2. Proof e^t>=t^5/5! for t=1/b>0 -> b^-4 exp(-1/b)<=5! b (tends 0). Then fix b and take N large to pay second term. No claim error tends to zero merely N→infinity at fixed b. If actual caller uses different finite chart u values, take max u and min margin across fixed finite collection, choose common b. This yields arbitrary reserve e*V_z. Actual full Euler product V_z contains all omitted target primes, not universal V(N) unrelated to carrier. Use same original normalization via FullPowerEulerNormalization and exact local factors.

Support of attached coefficient: if rough d<R and beta e<B, complete marked q=b_old*d*e (distinguish b_old from precision) <=N^Tplus*R*N^(nu0*b). Choose R=N^(nu-Tplus-20delta), nu0*b<delta; total q<N^(nu-19delta). For rough concatenated gates no extra beta slots are counted as rough primes; beta growth paid in M monomial/scale budget. Lower first rough square p1²<R can be ensured z²<R strictly by actual s>2 with compact margin; s=2 use zero lower multiplier a(2)=0 or actual buffered comparison, not illegal strict equality. For positive h(2) from previous feedback use count-level Buchstab route, not claiming a positive ordinary lower at s=2.

## 5. Both signs have complete well vector, not cube condition at every slot

For decreasing residual primes p1>...>pm retained by ordinary upper, cube gates at odd j: P_{j-1}p_j^3<R. At such j imply square since p_j>1. At even j, preceding odd cube P_{j-2}p_{j-1}^3<R dominates P_{j-1}p_j²=P_{j-2}p_{j-1}p_j² since p_j<=p_{j-1}. For lower, cube gates at even j; same argument for subsequent odd j>=3. At j=1 lower has no cube test, but p1<z<=sqrt R pays p1²<R. Unit rough product has no gates. Thus all full square conditions in both signs are proved directly. Append actual old marked slots with existing SP12–14, retaining all selected-remaining and W branch margins. No assumption upper-only fixedRoughSupport theorem also covers lower. Reuse actual LowerAdmissibleSet/UpperAdmissibleSet definitions in LiLiuPrereqWFSmallRosser and firstExitRetainedCoefficient_ordinaryParityRosser rather than building a parallel support library. Need exact index conversion decreasing slot j ↔ existing Finset admissibility before implementation.

## 6. Main-term consequence and unresolved exact atom license

Fix residual level R=N^r, cutoff z=N^u, s=r/u>=2 with actual buffers. Apply actualSmallRosserMinusDensity_lower_threshold at u,s and e; cap uniform. It yields M_full^- >= V_z*(F_lower(s)-e). UpperGeneralLimit gives M_full^+ <= V_z*(F_upper(s)+e) in same actual carrier. Combined §3–4 gives M_att^- >= V_z*(F_lower(s)-2e) and M_att^+ <= V_z*(F_upper(s)+2e). Multiplying by trueLi and actual marked reciprocal totient, local factor normalization yields original A(s),a(s) to arbitrary directed reserve. At fixed box levels, actual argument tends to intended s with buffering; ordinary continuous multipliers allow limit with all chart parameters fixed before N. This is a constructive two-sided main-term route using existing source providers, not a newly verified Lean proof or a claimed exact equality with the frozen modified sieve weights. Finite count sandwich plus SP22 with ACTUAL same attached rho would prove SP23. Still need exact proof that the attached ordinary coefficients have the original whole-box atom decomposition and licensed F043 insertion.

Why support alone is NOT the modified-atom proof: a raw parity Rosser retained support contains coupled product/cube walls within an exponent box. An unrestricted labelled convolution for that box need not equal its coefficient. Merely knowing all retained q satisfy square gates and their complement has small logarithmic measure gives no O(N/log^A N) signed error: raw absolute sum over a fixed thin wall can have size O(N*width), not small relative to N/log²N. Do not round individual sharp walls then declare error o(H_N). Two source-faithful options to examine: (a) actual L21 modified residual weights with directed pointwise bounds and small density difference, exact fixed labelled box expansion; (b) earlier V1 discrete mixed-wall Fourier identity on fixed boxes, preserving actual sharp support and all factorization gates with padding, and using uniform local M under twists. Option b requires proof restoring finite constants/log losses, exact separation, no licence for arbitrary coupled arithmetic filters. This round did not establish either complete modified atom expansion; keep SP11 (exact expansion) and SP18 open. A direct presieved Rosser alternative must prove those same constraints and maintain the original target; it is not a new assumption or expansion of scope.

## 7. Atomic construction nodes

| ID | direct inputs | output |
|---|---|---|
| LS01 | existing actual carrier split, prime order, R>1,z<=sqrt R | two exact rough parity Rosser coefficients |
| LS02 | existing ordinary finite sandwich on actual rough carrier | L_r<=I_r<=U_r (general carrier binding) |
| LS03 | existing small beta sandwich | B_-<=I_s<=B_+ |
| LS04 | LS02–03, I_s>=0 and c sign | lower attached divisor inequality |
| LS05 | sign identity a_-=-signAttachedValue(-c) | exact reuse of upper algebra, not negative upper sieve |
| LS06 | unique small/rough split, exact sum identity | same physical rho^- and |rho^-|<=1 |
| LS07 | projection lower, actual parity polynomial | M_full^-<=V_s M_r^- |
| LS08 | projection upper | V_s M_r^+<=M_full^+ |
| LS09 | existing physicalDensitySum_smallRoughRho_error, -c^- | directed lower density error with absolute rough mass |
| LS10 | existing upper density error | directed upper density error |
| LS11 | squarefree, coefficient bound, Euler expansion | A_r<=prod(1+1/(p-1)) |
| LS12 | positive V_r | A_r/V_r<=prod p/(p-2) |
| LS13 | factor identity and telescoping sum | correction product<=exp(3/4) |
| LS14 | actual Mertens or dimension-one local bound | A_r/V_r<=C(log z/log w)^2 (supplier binding) |
| LS15 | actual fundamental lemma E, b>0 | beta error ratio <=C'E*b^-4 |
| LS16 | exp Taylor term, fixed b then N | any directed reserve e*V_z |
| LS17 | rough and beta support, strict margin | complete modulus cap |
| LS18 | odd upper cube and ordering | upper all residual squares |
| LS19 | even lower cube, first cutoff and ordering | lower all residual squares |
| LS20 | actual lower threshold at fixed u,s | ordinary lower main bound |
| LS21 | actual upper limit | ordinary upper main bound |
| LS22 | LS07–16,20–21, trueLi and local normalization | both actual attached main-term estimates (supplier binding) |
| LS23 | exact original modified box coefficients or fully licensed sharp-wall route | actual signed atom expansion (OPEN) |
| LS24 | LS17–19,23, SP18/21 | both signs actual F043 licence (OPEN) |
| LS25 | LS04/06/22/24, SP22, actual centre | ordinary actual leaf count, then BC29 (OPEN) |

Before: unknown lower finite weight and main-term supplier. After: actual lower sources located, directed sign-sensitive finite construction, density projection and small-weight error, both-sided square support with explicit first lower condition. This is concrete mathematics with source references, no new formal verification. Remaining local gates: exact modified-atom / sharp-wall license LS23, F043/F041, source binding of normalization and lower carrier, WS44 and actual H248 archive, n48 directed endpoints. No new accepted Lean nodes/formulas; original and S1 F086 OPEN, construction LOCKED. No new axiom/sorry/admit/native_decide/unsafe.
