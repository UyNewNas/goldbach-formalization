# F086 v1 — P07 quantitative sharp walls, ordinary modulus mesh and fallback smooth gate circuit

Baseline fc400c4102181df84e9bb84ef9d7d530bca12830. Design only. Keep actual jointAP, actual fallback signedAP, exact common beta, original F086 joint bound and saved endpoints. No new theorem outside the original formula target; proposed shrinking-mesh proof is an alternative implementation of the original PP insertion argument, NOT an application of its fixed-finite-atom statement beyond hypotheses. No Lean edits or compiled credit.

## 0. Source and scope

Read actual:
- P5OriginalJointPresievedNativeReduction.lean blob 408c91d5c6c1838ffbfcc310aa8988540e2ffbfb, exists_original_joint_presieved_reduction: actual native mean plus jointAP and original fallback count; explicit signed term cannot simply be removed.
- P5OriginalJointPresievedCompiler.lean 33d6ed92c8b17a916a8bd5da97622cc6ce6f7f59: jointAP=sum rho(q)*chenQuotientPrimeAPError N trueLi(N) q; joint_exact_pushforward and joint_modulus_injective. P5OriginalJointPresievedArithmeticSupport.lean 3e7ec04a2f36f65587a6f8d1ebddb472c33084c6: q>0, squarefree, coprime N, |rho|<=1, q<N^(153/256).
- P5ZU1011OriginalSixteenJointNativeCompiler.lean 67d27e1672ed982039e72924ded70f8f1a100748: ordinaryTuples = jointSelector filtered tag!=0; fallbackTuples = same tag=0; source_partition. P5ZU1011OriginalSixteenMixedGatePrimeTests.lean 7f34dd7c8ff2b855492fd4d4c8f7c07052c78a4e: reduced proper affine forms, zero_row_independent, exact constant rows. P5ZU1011OriginalPairedFixedMaskHarmonic.lean 8645b36c1e7d3ffc23fcc8fd80d90bb16946f12c: originalDomain_outerUnion, keptDomain, kept_indicator_split, exact finite actual masks.
- P5ZU1011OriginalMaskSmoothBoxRealization.lean 2c295982fd494269b89bc9de6fe5fb1d1c6a37f8: baseGates, removedGates, original_indicator_split, original_mask_error_supported; current four-prime fixed mesh theorem alone does not handle shrinking widths. Need actual full circuit dictionary, not arbitrary E.
- P5ZU1011OriginalFallbackPositive.lean a555dac2cb58eec86ad28cda870ae371141caae5: rankWeight indicator of actual zero-tag word, first four positions literal marked tuple, tail is primeFactorsList (repetition allowed), product<N, all primes>=N^(417/5000), rank<=11, signedAP exactly sum over k in range12 primeProductSignedError. rank_product_sum and fallback_count_le_product retained. P5U6ManuscriptSwitchedPositive.lean 85c44c224e9100c4141e9c8a30a876e87d21ebd9: eventually_marked_switch_auxiliary_costs, Q subset Icc 1 N and unit norm on Q; fallback compact policy support further needs strict power cap <1 for center if expanded envelopes contain exact product N. Use inner smooth truncation with product strictly<N to avoid that issue, not modify Q/rho.
- TotientReciprocalBudget.lean c32141075f5479d74dbcc8707702a8e27fe8c51a: sum_reciprocal_totient_le_log, <=4(1+log max(1,D)) all positive integers. P09.T20.07/14 and P13.F17–19 design from 64d8eb6: fixed mixed divisor moments (not yet compiled) with shifted_tau_Icc_sum_le actual source-only supplier.
- Source manuscript distribution-prime-product-completion-20261010.txt blob 5e59d2881181b29446e5786584d6442e7a96fe04: fixed finite compiler scalar norm in section 1; polylog mixed Euler derivative norms allowed. P07 sharp extension needs separate uniformity audit below; no use of desired sharp result to pay its own residual.

Set L=1+log N, N>=3. All ranks, native owner grid, eta, original masks, common beta pair, affine gate coefficients fixed before N. Width exponent B may depend on requested accuracy A and those fixed data, never on summation integer. Marked/rough prime coordinates v_i=log p_i/log N. Ordinary slots bounded below by N^a with a=min(417/5000,nu0 epsilon^2)>0, upper<=N (active modulus). Fallback all word slots >=N^(417/5000). Only actual nonzero rows counted; finite E family consists of original empty/paired masks. Constant gates resolved exactly. Need actual gate inventory before instantiation (section 5).

## 1. Elementary quantitative affine-strip estimates (no PNT short interval)

For nonzero affine form lambda·v-b and width h, choose a fixed coordinate j with lambda_j!=0. Fix all other positive integers. In that coordinate the strip is an interval in v_j of length <=2h/|lambda_j|. Truncate to p_j in [N^a,N], so real interval [u,v] satisfies u>=N^a, log(v/u)<=2h log N/|lambda_j|. This holds uniformly in strip offset b (even N-dependent). Count integers, not primes.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P07.Q01 | lambda !=0, finite coordinates | choose least j with lambda_j!=0; fixed denominator |
| P07.Q02 | Q01, fixed other coordinates, abs(lambda·v-b)<=h | interval for v_j of length <=2h/abs(lambda_j), solve linear inequalities |
| P07.Q03 | Q02, v_j=log n_j/log N, N>=3, n_j>=N^a | interval [u,v] after truncation, u>=N^a, log(v/u)<=2h log N/abs(lambda_j); empty interval zero |
| P07.Q04 | 1<=u<=v | sum_{integer u<=n<=v}1/n <=1/u+log(v/u), decreasing 1/t and first integer term; endpoints inclusive |
| P07.Q05 | Q03–04 | single-coordinate harmonic strip <=N^-a + 2h log N/abs(lambda_j) |
| P07.Q06 | each of remaining m-1 slots in [1,N], Q05 | full reciprocal-product strip sum <=(N^-a+C_lambda h L)*L^(m-1), by finite Fubini and harmonic <=L |
| P07.Q07 | finite fixed family of proper gates, maximum fixed rank m | union strip bound <=C(N^-a L^(m-1)+h L^m) by nonnegative union bound; no constant row included |
| P07.Q08 | h=L^-B, B>A+m+2 | Q07=O(L^(-A-2)) eventually, power N^-a beats each fixed log power |
| P07.Q09 | Q03, product n_1...n_m<=N, P=prod_{i!=j} n_i | upper interval endpoint v<=N/P and N/P>=N^a whenever nonempty |
| P07.Q10 | Q03,Q09, h log N<=1 eventually and fixed lambda_j | v-u=v*(1-exp(-log(v/u)))<=v*log(v/u)<=C_lambda(N/P) h L |
| P07.Q11 | Q09–10, integer interval count <=v-u+1 | count <=(N/P)*(C_lambda h L+N^-a), since 1<=N/(P N^a) |
| P07.Q12 | Q11, sum reciprocals of remaining coords <=L^(m-1) | raw number of labelled words with product<=N in strip <=C N*(h L^m+N^-a L^(m-1)) |
| P07.Q13 | Q12, finite fixed gate family, same h | union bound on raw word mass with multiplicity, not number of distinct products |
| P07.Q14 | Q13 and B>A+m+2 | raw word mass O(N L^(-A-2)); only uses all-integer bounds |

Q04 and Q11 include equality points, no deletion of arithmetic equality. m>=1 (m=0 gates constant). Coefficients may depend on original fixed owner/policy/rank, finite family of lambda -> uniform maximum. If variable coefficient arises, require fixed positive lower bound on chosen abs(lambda_j); no inference from mere nonzero. Gate count fixed, not number of all mesh faces.

## 2. Ordinary signed AP boundary: direct absolute payment

Partition ORIGINAL active marks into clean half-open boxes of mesh h=L^-B and crossing boxes. Original native grid remains fixed, actual Z,D and common beta unchanged. Refine joint prefix and residual slots together in log space. A box is clean only if every proper affine gate needed for original coefficient/support is uniformly true on its closed hull (strict rows strictly true); constant rows evaluated exactly. If an actual point belongs to a discarded box then some proper gate has distance <=h*sum_i abs(lambda_i) from its wall (use actual point and violating point in closure). Rough repeated labels: don't demand strict separation within equal labels for clean gate check if sorted-word Rosser test uses sorted coordinate endpoints; sorting within same bin leaves upper endpoints unchanged. Repeated-prime exclusion stays as explicit global squarefree condition. Can alternatively discard same-label pairs with |v_i-v_j|<=h as a wall; this costs Q07 and avoids tied label sorting on the interior. This latter simpler option leaves all actual close-prime pairs in the paid residual, not silently discarded.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P07.O01 | fixed native owner/circuit, proper finite gate inventory, half-open fine log grid, constant rows exact | unique box per actual point, native owner retained |
| P07.O02 | actual point v satisfying gate, box closure contains violation or equality where strict interior required | 0<=b-lambda·v<=h sum abs(lambda_i), by coordinate distance; same for weak/negated tests |
| P07.O03 | O02, any fixed order/label proximity wall v_i=v_j including within repeated rough bin | discarded actual mark slots lie in union of fixed proper strips of width O(h); no mesh-face union needed for modulus side, sharp half-open boxes allowed |
| P07.O04 | actual q active, canonical sorted rough slots d, beta e, q=e prod p_i, injective original mark | q represented by at least one word and unique small factor, all p_i>=N^a, e>=1, rank fixed <=R+4; use previous W17/P17 |
| P07.O05 | O03–04, \|rho(q)\|<=1, q positive, e<=N, Q07 | sum_bad \|rho(q)\|/q <=L * sum_reciprocal_product_strip <=C (h L^(m+1)+N^-a L^m); may overcount marks, no cancellation used |
| P07.O06 | same, actual q squarefree, phi multiplicative across e and slots, each prime>=2 | 1/phi(q)<=2^m/(phi(e)*prod p_i) |
| P07.O07 | O06, sum_reciprocal_totient_le_log, Q07 | sum_bad \|rho(q)\|/phi(q)<=4*2^m*L*strip harmonic bound <=C(h L^(m+1)+N^-a L^m) |
| P07.O08 | q>=1, chenPrimeAPCount literal prime subset of positive integers <=N congruent N mod q (verify exact carrier) | chenPrimeAPCount <=N/q+1; integer progression count, includes any centre if present |
| P07.O09 | O05,O08, support cap q<N^theta0, theta0=153/256 | abs bad progression <=N*O(h L^(m+1)+N^-a L^m)+N^theta0 |
| P07.O10 | O07, 0<=trueLi(N)<=2N/log N from eventually_currentChen_trueLi_le | abs bad main <=C N*(h L^(m+1)+N^-a L^m) (weaken safely for log N>=1) |
| P07.O11 | O09–10, exact chenQuotientPrimeAPError definition | abs bad jointAP <=C N(h L^(m+1)+N^-a L^m)+N^theta0 |
| P07.O12 | O11, B>A+m+2, theta0<1 | bad jointAP=O_A(N/log^A N), stronger than fixed reserve; use original H_N lower normalization to pay reserve |
| P07.O13 | actual clean/bad mark partition, joint_exact_pushforward and linearity | full jointAP=sum_clean AP_atom + bad jointAP, exact same rho, count/trueLi mean; no assumption on boundary count positivity |
| P07.O14 | clean sharp boxes width h, fixed ambient log cube, m fixed | at most C(1+h^-1)^m=O(L^(Bm)) atoms; each anchor fixed per atom and length prior to q-sum |
| P07.O15 | original G24.P15 ell<tau/2, fixed R and h eventually <=tau/(2*(4+R)) | original endpoint ratio/gates and relaxed support apply unchanged to each clean box |
| P07.O16 | O01–03, T12 clean coefficient identity and exact residual normalization | every clean rho_atom exactly its original mark pushforward, all original q legality, small beta, sign; construction needs actual gate inventory, no new arithmetic filter |
| P07.O17 | O14–16, uniform single atom signed PP with accuracy A+Bm+2, trueLi bridge in section 4 | full clean sum O_A(N/log^A N); uniformity is OPEN until section 5 audit |
| P07.O18 | O12–13,O17 | original sharp jointAP bound without discarding any physical contribution |

Ordinary mesh faces are exact half-open ownership, not smoothed because these are MODULUS coefficients. Do not multiply by smooth weights on these boxes unnecessarily, or pay all moving mesh faces with width h (would not shrink total). Original fixed native mean and attachment/centre reserve unchanged; only decompose signed jointAP.

## 3. Fallback sharp word: smooth fixed circuit and quantitative signed boundary

Do not split into L^B boxes in prime-product variables if a single fixed smooth Boolean circuit suffices. Define a C-infinity step g:R->[0,1], g(t)=0 for t<=0, g(t)=1 for t>=1. For any nonconstant affine inequality lambda·v<=b or <b, use g((b-lambda·v)/h). Exact constant rows are 0 or 1. Products implement intersections, 1-g complements, and 1-prod(1-g_i) unions. Away from all |lambda·v-b|<=h, circuit exactly equals its sharp indicator, including ordering/rough cutoff tests. Need exact original rankWeight dictionary: first4 tuple, sorted ascending tail (weak comparisons with repetition), every tail prime>=original cutoff, product<N, mask/tag=0, original prime coprimality tests kept as actual slot restrictions only if original smooth PP permits them. The exact arithmetic prime divisibility filters by N (if present on marked slots) must not be silently approximated by geometry; can remove them with power-small divisor mass if their support is p|N, p>=N^a, using section Q12 with fixed p, and mixed moment below. Product=N wall included; use separate inner factor g((1-sum v_i)/h) so smooth W=0 on product>=N even if other Boolean operations could allow it. Lower cutoff inner or compact outer factors at a/2; any introduced residual between sharp and smooth lies within original wall strips, or outside actual original prime support only after separately proving exact envelope. Cap N on word variable remains literal.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P07.F01 | actual fallback rankWeight nonzero -> actual label, original tuple/roughNumbers/product data, primeFactorsList sorted, positive tail product | necessary geometry and actual ordered tail conditions |
| P07.F02 | prime word with first4 reconstructing t, exact tag/mask/source conditions, ascending tail primes >=cutoff, product<N | r=tail.prod positive, r primeFactorsList equals tail by unique prime factorization + sortedness; actual roughNumbers membership; hence label and rankWeight=1 |
| P07.F03 | F01–02, exact actual fixed finite original masks and rank<=11 | Boolean circuit of original proper affine gates plus explicitly isolated prime arithmetic conditions; still requires literal source dictionary (not proved for arbitrary E) |
| P07.F04 | fixed smooth step, h=L^-B>0 | each nonconstant gate approximation in [0,1], equal exact gate outside strip |
| P07.F05 | F04, finite circuit using product, complement and union | smooth geometric circuit in [0,1], equals indicator outside union of strips (structural induction) |
| P07.F06 | F05, extra compact coordinate cutoff, inner product<N and lower cutoff | W smooth, supported positive primes with p_i>=N^(a/2), product<N; original sharp W0 differs only on fixed gate strips or explicitly isolated arithmetic exceptions; verify same carrier |
| P07.F07 | F04–06, fixed derivative order d and fixed circuit | mixed log-coordinate derivative bound O_d(h^-d) by chain and finite Leibniz; Euler derivatives in log(p_i/U_i) acquire (log N)^-1 each, hence fixed polylog bound. Compact chart cutoff and trim paid by original P12/P13 |
| P07.F08 | F06, Q13 with lower a/2, R(u)=W0-W, \|R\|<=1 | sum_{words}\|R(u)\|<=C N(h L^k+N^(-a/2)L^(k-1)), excluding any separate arithmetic exceptions |
| P07.F09 | isolated prime p\|N in one slot with p>=N^(a/2), others product<=N/p, k fixed | raw exceptional word mass <=C N^(1-a/2) L^k: sum_{p\|N,p>=N^(a/2)}1/p <=(log N/log2) N^(-a/2), remaining integer tuples <=(N/p)L^(k-2) for k>=2 (k=1 separately <=log N/log2) |
| P07.F10 | F08–09, fixed k, B chosen | total raw residual mass M_R=O(N L^(-D)) for any prescribed fixed D by choosing B>D+k+2; no signed distribution premise |
| P07.F11 | actual compact rho with norm<=1, q>=1, each residual b=prod word<N | progression modulus sum absolute <=tau(N-b), since q divides N-b>0 |
| P07.F12 | a_b=sum_{u:prod=b}\|R(u)\|, each word weight<=1 and k fixed | a_b<=tau(b)^(k-1) for k>=1 by choose first k-1 divisors, last determined; k=0 actual weight zero by rank>=4 |
| P07.F13 | F11–12, Cauchy-Schwarz with a_b nonnegative | abs residual progression <=sum_b a_b*tau(N-b)<=sqrt(M_R)*sqrt(sum_b a_b*tau(N-b)^2) |
| P07.F14 | F12, prior P13.F17–19 mixed moment with x=N,a=N,kappa=0 and R=k-1,S=2, actual shifted carrier subset 1..N-1 | second sum <=C N L^E, fixed E independent of B; requires actual finite moment supplier binding |
| P07.F15 | F10,F13–14, D>2A+E+2 | abs residual progression=O(N L^(-A-1)) |
| P07.F16 | F10, actual compact support Q subset Icc 1 N, \|rho\|<=1, TotientReciprocalBudget | abs residual primitive mean <=M_R *4L=O(N L^(1-D)) |
| P07.F17 | F15–16, exact Part3.primeProductSignedError | abs sharp-minus-smooth signed error=O_A(N/log^A N); both terms supported b<N, no tau(0) |
| P07.F18 | F07, original actual compact modulus compiler and uniform smooth PP | smooth W error O_A(N/log^A N); verify original chart licence and allowed derivative norms. No sharp assumption |
| P07.F19 | F17–18, fixed 12 ranks | original exact fallback signedAP=O_A(N/log^A N) with same Q,rho; rankWeight and positive terminal unchanged |

F02 includes literal original cofactor tail weak ordering (do NOT discard equal primes). F07 does not assert arbitrary W belongs to PP class. If actual word has arithmetic conditions beyond prime factors of N and the fixed finite geometric mask, keep F03 blocked. F14 uses prior moment as design, not compiled evidence. F18 still depends on shared real medium estimate and actual compact coefficient licence. The earlier B40/B43 positive-wall-count candidate is not required if this signed route closes.

## 4. Ordinary prime variable trueLi bridge (P10.1)

For q>0 coprime N, prime product rank 1 with p<=N: progression equals chenPrimeAPCount after verifying actual carrier; primitive mean equals (pi(N)-#{p<=N:p prime,p divides q})/phi(q). Thus actual error with trueLi differs from rank1 primitive error by (pi(N)-trueLi(N)-#{p|q})/phi(q) with exact sign. Need actual definitions (chenPrimeAPCount may include endpoint or other carrier restrictions; inspect). Correct direction: AP_trueLi = PP_primitive + (pi(N)-trueLi(N)-#{p<=N:p divides q})/phi(q). Use actual prime count PNT with log-power accuracy at q=1 (original classical input boundary), NOT infer from mere Li asymptotic. If carrier excludes prime endpoints, add exact endpoint correction. For ordinary low primes p<N^a_star with fixed 0<a_star<1, nonzero N-p shift yields divisor sum <=N^o(1) per prime, hence O(N^(a_star+delta)); primitive mean O(N^a_star L). Upper near N smoothing width h in log coordinates can pay by Q12/F13–16 (k=1); exact p=N is impossible for sufficiently large even N. Need exact primitive correction sum <=sum_q |rho|*omega(q)/phi(q) small: naive bound only polylog, but q includes fixed at most R+4 large slots and e small; omega(q)<=log N/log2, sum <=4L, giving O(L^2), harmless. No need new theorem on primes dividing q. Use same atom family total scalar when bounding per atom or exact full rho unit support for this mean conversion.

## 5. Mandatory uniformity audit (real remaining design blocker)

Ordinary shrinking mesh is not a direct use of the original statement's fixed finite scalar norm. To avoid a new external hypothesis, rederive only the scalar assembly from original per-atom proof: each atom has fixed rank ceiling, common beta, same zeta/sigma/omega, fixed actual relaxed cap and |scalar|<=1 (prod group factorials<=original factorial); each chart coefficient norm and fixed divisor exponent uniform across atoms, intervals, targets; choose one local accuracy A+Bm+2 (and include every HB/dyadic/Fourier logarithmic loss BEFORE selecting H); all remaining constants/thresholds depend on these fixed parameters, not mesh index or anchors. Existing RestrictedMediumTarget is family-uniform, but real supplier M14 must accept this family with exact SW, chart/residue and NumericGates. For long branches ensure original uniform proof constants depend only on derivative norms and fixed parameter/rank, not minimum box width or endpoint distance; for low-rank classical BV ensure same physical complete support and bounded coefficients. Fourier part already uses fixed-order polylog derivative control. Sum over O(L^(Bm)) atoms after uniform per-atom bound. This establishes only the needed logarithmic multiplicity extension from original proof, not a blanket PP theorem. If any step uses fixed finite selection to choose constants nonuniformly, this route stays blocked; do not replace fixed-finite hypothesis in Lean by arbitrary polylog without proof.

Next concrete tasks: (i) extract literal jointSelector/paired mask + actual Rosser gate inventory and fallback compact licence; (ii) verify exact chenPrimeAPCount carrier and trueLi correction; (iii) bind Q04/Q11 and shifted moment to pinned Lean types/receipts; (iv) certify all uniform per-atom constants against original proof. H248 count/actual density and n48 endpoint still open; P15.M14 shared spectral estimate still open. No new external theorem or axiom. No code/compilation. P07 mathematical quantitative boundary mechanism proposed and derived on explicit inputs, not actual F086 closed. DESIGN_OPEN / NOT READY.
