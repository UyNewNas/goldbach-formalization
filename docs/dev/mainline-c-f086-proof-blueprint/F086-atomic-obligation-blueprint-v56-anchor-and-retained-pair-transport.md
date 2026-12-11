# F086 V56 — Gamma1 and retained ordinary/moving Pair descendant transport

Baseline V55 d3566cdd4782f34b64afde01e18ea3ad292d3259. DESIGN ONLY. Original short Seed branch, actual marked paths, E=false, ALL16, same Q, H248/n48/K0/B48 unchanged. No Lean edits/build or numerical certificate replay. This closes local mathematical transport for three additional components, conditional on existing manuscript primitive suppliers; it does not close the long signed AP or full F086.

## 1. Source audit and exact fixed-floor restriction

Read at baseline:
- P5ZU1011OriginalSameQSeed.lean: eventually_cell_gammaOne, gammaOneAPPart_short_bound, exists_cell_gammaOne_long. Main term calls nativeUpperDensity_bound with positive eta; short uses top-four uniqueness and richert418(3).
- P5ZU1011OriginalSameQSeedPairs.lean: eventually_seedPair_native_upper calls nativeUpperDensity_bound (eta := a/20), where a is original fixed root floor. eventually_cell_seedPairTheta_upper uses pointwise ordinaryPairTheta_le and uniform harmonic inputs hharm; its only root dependence is the floor and actual root admissibility. exists_cell_seedPair_short_paid calls exists_native_pair_short_paid.
- P5U6ManuscriptPairShort.lean: exists_native_pair_short_paid is generic in iota and rank, labels N E, baseModulus, tag:Fin2, slot, cap, cut, level, product, tag-slot injection and slot prime floor. IMPORTANT its floor exponent is hardcoded a/(227/50), not generic. Its proof uses prime_prefix_count_le at that exponent, multiplicity 2*floor(1/e)^rank, actualSmallRosserPlus_abs_le_one, richert418 and eventually_logSaving_le_singularNormalization. Parameterize exponent e>0 in this proof rather than falsely claim the existing declaration directly accepts descendants.
- P5ZU1011OriginalSameQSeedMovingPairs.lean: eventually_cell_gammaSevenEightTheta_upper calls same harmonic adapter with exists_movingPairHarmonic_upper, movingPair_mem_closed, tag=0. The sum of its two frozen integrals is ordinaryTriangle a1+ordinaryRectangle a1 a2.
- P5ZU1011OriginalSameQSeedFeedbackCounts.lean: retainedPairTheta_split, ordinary_remainder_le_retained, moving_remainder_le_retained are already independent of Four/rank. eventually_retainedPair_upper fixed floor uses seed_pair_geometry and eventually_seedPair_native_upper; retainedPair_centre_le root rank6; exists_cell_retainedPair_remainder_upper exactly splits by coprime N, actual retained AP short/long, subtracts extracted mass, pays centre. No substitute coefficient.

## 2. Common setup

For each fixed depth i<=3 and fixed path k, use V55 S_k, injective b and D_k=image b S_k. Rank r=4+2i, a_i=(417/5000)/5^i, U=Q/b>=N^a_i, Q<=N, b>0, b coprime N, old primes >=U^(1/(11/5)) with actual gates retained. Q and marks unchanged. e=a_i/(227/50)>0. As N grows, N^a_i and N^e tend to infinity. No root-only Four object fabricated.

## 3. Gamma1 transport (G01–G07)

G01 For s=227/50 or 353/100 define z=U^(1/s), cap=ceil z. From U>=N^a_i, 1<s<=227/50, z>=N^e, 1<z<=U<=N and b<=N. log ratio log U/log z=s by log_rpow. All positivity proved from N>1.
G02 Instantiate original nativeUpperDensity_bound (eta:=e) with tolerance epsilon/5. Use existing sieveCount_le_nativeUpper, nonnegative logarithmicIntegral N / totient b, exact singleton Theta normalization. Clean anchor <= source count by clean_anchor_le_source. For each b:
 C_s(b) <= (wuUpperCoefficient(s)+epsilon/5)Theta_b + nativeUpperRemainder(N,b,cap,z,U).
G03 Sum b over D_k (V55 I05). Add 4 times s=227/50 and 1 time s=353/100; main coefficient 4Fhat(227/50)+Fhat(353/100)+epsilon. Exact AP unchanged.
G04 Split each remainder at full modulus X=panModulusCutoff N B. Support k' squarefree, nonzero, coprime b*N, actualSmallRosserPlus absolute <=1. All old slots >=N^e. For fixed full modulus m<=X<=N, at most floor(1/e) distinct eligible prime divisors (product of these divides m). At most floor(1/e)^r ordered words, injectivity V55 I03; k' determined by b*k'=m since b>0. Thus absolute coefficient sum <=floor(1/e)^r, even without invoking top-rank uniqueness. This weaker fixed constant suffices for classical BV. No claim each actual signed long coefficient has same bound over arbitrary larger moduli.
G05 group exact finite sum by full m; abs triangle only for short part, use primeAPPrefixMaxError and richert418(3). Bound fixed constant times C N/log^3 N; invoke existing eventual_logSaving_le_singularNormalization. Choose reserve/5 per weighted cutoff per path. All thresholds common in N; no per-growing-label budget.
G06 retain original long signed AP on actual native support exactly; result sum anchors <= original main term + gammaOneLongAP(N,Q,D_k,B)+reserve_k H_N. G07 sum paths with reserve/7^i. This is local Gamma1 design; long signed AP estimate remains open.

## 4. Pair geometry without fixed-root helper (P01–P05)

For either original retained family P=seedRetainedPairComplement moving, p<q, p>=z=U^(50/227), q<=U^(25/61), so both >1. m=b*p*q, R=Q/m=U/(p*q). Let y0=min(z,sqrt R); y=y0 if ordinary, min(p,sqrt R) if moving. P01 m positive, R>=U^(1-50/61)=U^(11/61)>1, m<Q<=N, R<=N. R<=U^(1-100/227)=U^(127/227). P02 sqrt R>=U^(11/122); z>=U^(11/122), p>=z; hence y>=y0>=U^(11/122)>=N^(a_i/20)>1. Exact rational check 50/227>11/122>1/20. P03 y<=sqrt R, so log R/log y>=2; log R/log z<=127/50<3; log R/log y0=max(log R/log z,2)<=3, and y>=y0 gives same upper bound. y<=R. No need to invoke fixed-floor seed_pair_geometry. P04 original cap ordinary ceil z, moving N. y<=cap since y<=z or y<=p<=m<=N. Actual count cutoff ordinary z, moving p, so y<=actual cutoff; upper roughness direction and source sieve inclusion as existing eventually_retainedPair_upper. P05 use nativeUpperDensity_bound eta=a_i/20 (verified generic call in anchor/pair source) and proof of eventually_seedPair_native_upper: jr1965F_eq_of_le_three gives wuUpperCoefficient=1; multiply by nonnegative Li/totient and identify Theta. Obtain actual pointwise bound C(b,p,q)<=(1+epsilon)Theta_{bpq}+nativeUpperRemainder(N,bpq,cap,y,R), without new density theorem or new coefficient.

## 5. Original pair main-term and extracted mass transport (P06–P10)

P06 Full ordinary/moving pair family uses same closed domains and fixed integrals I_ordinary,i or I_moving,i; original harmonic input hharm uniform for U>=T. As U>=N^a_i, choose one eventual threshold for T_0,T_1 and N^e>=3. Old b coprime N, p,q from native N-masked windows, p,q>2 and ordered; bound log coordinates x_p<=x_q<=25/61. Apply existing ordinaryPairTheta_le (source call in eventually_cell_seedPairTheta_upper), multiply uniform harmonic bound by nonnegative Theta_b. Sum two tags and then D_k; yields full mass <=(I_moving+integralError)M_k or (I_ordinary+integralError)M_k.
P07 use retainedPairTheta_split exactly: retained mass + extracted mass = full mass. Extracted mass nonnegative because actual Theta nonnegative. Thus retained mass <= (I+integralError)M_k - extractedMass. Do not deduplicate across paths or tags.
P08 multiply by (1+epsilon)>=0. In scalar final sum retain -(1+epsilon) extractedMass <= -extractedMass; direction uses nonnegative extracted mass. Do not pay extraction twice.
P09 use retainedPair_mask_iff and b coprime N to split literal retained complement into actual coprime retained and noncoprime remainder; exact finite sum, no deletion.
P10 ordinary_remainder_le_retained and moving_remainder_le_retained use only U>1; ordinary retains independent seedCleanCornerCount including equality face, moving uses smaller-prime cutoff; apply pointwise then sum. No corner estimate claimed.

## 6. Pair short AP and centre payment (P11–P15)

P11 fixed label type (old word length r, tag:Fin2, raw pair of Nat), active predicate exact original path recovered from word and pair windows. No type depending on N. Extended slots old word followed by pair in raw fixed order, rank r+2; product=bpq. Tag+slot injective by V55 I03 and raw pair recovery. All prime slots >=N^e. Do not require all appended retained pair slots strictly below old last; such assertion is unnecessary for counting and not implied by the retained windows. Actual selected/full gate licence for long pair atoms is a separate shared input.
P12 for fixed full m<=X<=N, number of labels <=2*floor(1/e)^(r+2) by prime divisor bound, including possible repeated slots, tag and exact word recovery; attached k' determined. Each actual Rosser coefficient abs<=1. Replicate exists_native_pair_short_paid proof with e parameter (fixed positive), group by m, use original coprime support and richert418, pay arbitrary reserve/2 H_N. Existing fixed-floor theorem cannot be directly applied. No unbounded multiplicity from number of roots/descendants.
P13 bad centre: if gcd(bpq,N)>1, prime l divides both; literal output n prime with bpq|N-n implies l|n and n=l, so n|N. For each n|N, n<N, number of tag/extended-slot labels dividing N-n <=2*floor(1/e)^(r+2). Sum over n, bound by that constant*omega(N)<=constant/log2*log N. Original eventual_powerLog_le_singularNormalization pays reserve/2. Sum fixed paths using reserve/7^i.
P14 exact AP short/long split seedPairAPPart_split; signed long part unchanged. Combine P05–P13:
 retained literal pair count <= (1+epsilon)[(I+integralError)M_k-extractedMass_k] + seedRetainedPairLong moving N Q D_k X + reserve_k H_N.
P15 add independent corner for ordinary via P10; moving has no added corner. Sum paths. This is mathematical local transport with original uniform density/harmonic/short-BV inputs, not verified Lean or signed long AP closure.

## 7. Status and stop

D08 local source transport for negative singleton V55 (generic short/native signatures still to check), Gamma1, ordinary pair, moving pair V56. Remaining local Corner and Gamma9–21 switched tail, D09 actual leaf, H248 other branches; shared signed F041/F043 and F023/F037 actual same-rho providers remain OPEN. No claim root-only source declarations already compile for descendants. No change to coefficients, H248 threshold or original terminal. design_complete=false, construction_ready=false, kernel_accepted=false.
