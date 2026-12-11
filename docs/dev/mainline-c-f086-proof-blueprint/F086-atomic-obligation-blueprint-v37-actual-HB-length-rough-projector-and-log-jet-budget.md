# F086 V37 — actual HB length, singleton rough projector, and uniform log-jet budget

Baseline V36 f7606aa1cda4f0058a2e3e5747bf4f5fa95b9e50. DESIGN ONLY. Original S1 E=false, original H248/n48, K0, B48, both signs and all original occurrences unchanged. No Lean edits, build, numerical replay, new assumption, or production closure. This corrects V36 and supplies an explicit rank-one source-side analytic admission construction (not a proof of the signed Medium estimate).

## 1. Mandatory corrections to V36

V36 §2.2 must NOT be used to set U=x^(2*zeta) for an actual HB chart. U is the lower length of the actual selected dyadic slot, not a free parameter. Retain every U in the permitted interval [x^(2*zeta), x^(1/3+zeta/2)]. Set A=U*x^(-zeta), so A lies in [x^zeta,x^(1/3-zeta/2)]. At x<=C*N, the strict zeta/2 reserve absorbs C uniformly and gives A<=N^(1/3) eventually. This is the exact forall U interface of exists_actual_all16_medium_numeric_threshold, not a special U witness. The three reserve monomials gain x^(2*zeta), x^zeta, x^(23*zeta/16); with raw reserve 3*zeta the remaining reserves are zeta,2*zeta,25*zeta/16 respectively. First factor a<=A gives zeta reserve. sigma=zeta/2000 fits all four. No need to reprove existing arithmetic gate declarations. Endpoint dyadic Q_j<=actual endpoint bound inherits all inequalities by positive exponents. Pointwise integer factors do NOT imply fixed group tensor; use V11/V12 whole endpoint words.

V36 §8's sole-coefficient claim is withdrawn. jointPresievedSigma is the upper ordinary ALL16 candidate for its actual rowD,rowZ; it does not give the enhanced H248 receiver, the lower anchor, the rounded two-sided coefficient of V11, or the switched positive compact coefficient. Each actual count must carry its own Q,rho, sign and density. In particular the old unenhanced receiver must not be rewritten into the V23 H248 endpoint. An arbitrary E is not a licensed smooth mask; scope here E=false. Any changed rounded coefficient needs its own pointwise sieve and density comparison, as V10/11, not an unsupported equality to jointPresievedSigma.

Source: P5OriginalOrdinaryWholeAtomMediumGates.lean 770a0c3cd09d908fc0eff8033145a7db928d6e90; P5OriginalAllSixteenPresievedMediumNumericGates.lean 32b72d70ea63d27e357bcf83dead34a6b4410736. Existing checkpoint 20261210-reused-medium-licence-presieved-count-recovery.json 453caf1a7e56b4d6cac38fd870e98d1f085c87b0 records local recovered numeric objects; not root or source tensor acceptance.

## 2. Bind the actual singleton HB input, including a missing rough mask

P5OriginalJointPresievedHBAggregate.lean blob 7390ca941501c060730cc52f832e222a9dd36814 (source-only/20261210-f086-presieved-hb-aggregate/src/ImbalancedChen) consumes W=primeTrim(N,kappa,p)*originalDyadicChartWeight(nativeCutoff,0,j,p), cap N, same activeSupport and jointPresievedSigma. Its exact HB expansion is UNROUGH. P5U1011NativeSingletonHBChart.lean 6c5f1750b4d7af204ef8ac9ca1647647fe26c04d likewise. Part3LabelledHeathBrown.lean 5f4999b371873a6ef60cbac2144f7414ebaa0c80 defines labelledHeathBrownOrderMass with the exact per-original-group cutoff (2R)^(1/3) and inverse log. The existing finite identity is reusable, but its unrough HB slots do not satisfy MediumAdmissible.

Here is a direct same-rho correction. For a fixed chart R=2^j and fixed lower trim T=N^(1-kappa0) (use literal source trim scale, with constant changes harmless), nonzero retained W implies T<=m<=N and R/2<m<2R, hence R>=T/2. Put
 z_R = exp((3/2)*log R/(log log R)^3).
For large N uniformly in these R, 2<z_R<R/2. Define J_R(m)=1 if no prime <=z_R divides m, 0 otherwise, including J_R(1)=1. Then W(m)J_R(m)=W(m) for every prime m on the retained chart. This is a pointwise identity at the PRIME source, before HB. It is not an arbitrary replacement of the expanded HB slots.

To transport through the existing normalized VM receiver, write M(m)=Lambda(m)/log m (zero at m<=1). 0<=M<=1 and M vanishes away from prime powers. The difference W M(1-J_R) has absolute value <=1, supported on proper prime powers (primes were just shown unchanged). For a fixed coefficient with |rho(q)|<=1 and support q<=D<=N^theta, theta<1, its signed error is absolutely bounded by
 sum_{m proper power<=N,m!=N} [tau(|N-m|)+sum_{q<=D}1/phi(q)] + D+sum_{q<=D}1/phi(q).
The last term pays m=N separately; never use tau(0). There are <=sqrt N * floor(log_2 N) proper powers by counting all integer bases >=2 and exponents 2..floor(log_2 N). By V31 divisor and reciprocal totient bounds, choose eps<(1-theta)/4 and eps<1/8: the first sum is O(N^(1/2+eps)log^2 N), the last O(N^theta+log N). Thus the correction is O_A(N/log^A N) for every A, uniformly j. This does NOT use monotonicity of signed error under restriction. Summing O(log N) charts still pays every log power. Existing proper-power payment may be reused only if its proof is absolute on this same residual subset, or apply the displayed estimate. At n=N retain the original residue and inclusive endpoint.

Now call the existing exact HB identity with W'=W*J_R, allowed because its support is a subset of W and it meets m<=2R. For every ordered HB tuple (positive integer slots), J_R(prod n_b)=prod J_R(n_b), directly from prime divisibility of a finite product. All HB slots are now genuinely rough, with the SAME z_R fixed before summing any modulus, frequency, or individual slot. Unit slots carry projector 1; log(1)=0. The prime-source rough insertion, VM residual, and HB multiplicative transfer are three separate edges. Do not insert a projector into already-expanded HB terms individually without this exact derivation.

## 3. Upper endpoint smoothing before HB (only rank-one source)

The existing aggregate has cap N, which is a hard endpoint. For an arbitrary requested log saving A_0 choose integer B_e>A_0+4, H=N/log^(B_e)N. Multiply retained source by smoothTransition((N-m)/H), which equals 1 for m<=N-H and vanishes for m>=N. Keep original inclusive cap N; do not extend it. For real/natural H use ceil H for integer counts. At normalized VM level |M|<=1, so the difference is supported on N-H<m<=N and has abs<=1. Same rho signed error:
 - progression part for m!=N: sum_{d=1..ceil H} tau(d) <= ceil H*(1+log(ceil H)), by counting pairs ab<=ceil H and harmonic sum;
 - exact coprime mean: <=(ceil H+1)*e*(1+log D), by V31;
 - exceptional m=N: <=D (all moduli, no divisor-of-zero).
Thus O(N/log^(B_e-1)N+N^theta+log N). This pays every requested reserve at the chosen B_e, including chart overlap if applied before exact dyadic partition. Apply before VM-to-HB expansion (or sum partition of unity first), so no divisor-order loss from expanded HB coefficients in this step. The lower trim already uses original smoothTransition(m/T-1); verify the literal primeTrim scale and direction during source binding, not a guessed equality. This is an additional error payment, not an alteration of the frozen arithmetic count. For switched rank>1 use V33/34 mixed moments and actual positive transfer, not this rank-one proof.

## 4. Complete scale and common rough threshold

Retain only HB rectangles intersecting original nonzero smooth chart; each individual positive slot lies in its dyadic interval, respecting existing Ioc owner (U,2U] rather than arbitrarily changing endpoints. With at most six slots, product of their lower lengths P lies in [R/128,2R] by m in (R/2,2R) and m<=64 P. When selected slot has length U and complementary product receives dyadic length V, the complete x=UV lies within fixed positive multiples of R (e.g. R/256<=x<=128R for occupied block). To see this even if other tuples of the rectangular carrier do not hit the original smooth weight, V is the lower owner of some complementary product, and lies between P/U divided by 2 and 32*P/U. Unit complementary product use V=1; constants may be enlarged, no N-dependence. Thus log x=log R+O(1); loglog x=loglog R+o(1) uniformly. For f(t)=log t/(log log t)^3,
 f(x)/f(R)=(log x/log R)*(loglog R/loglog x)^3 ->1 uniformly in fixed scale ratios. Choose a common threshold making 3/4<=f(x)/f(R)<=3/2. Then
 x^(1/(loglog x)^3) <= z_R <= x^(2/(loglog x)^3).
For nonzero rough slot coefficients every prime divisor is >z_R, hence strict required roughness holds even when the first inequality is equality. This solves the common z vs moving complete-scale issue for actual rank-one charts; z_R is not chosen after the modulus. For each actual medium U in the V32 branch classification, U>=x^(2*zeta), use V32 Brun/SW derivation at this exact z_R. The small-q Mobius SW classical source must still be bound to the registered source, not invented as new axiom.

## 5. Quantitative actual compact log extension (rank one, not arbitrary G)

Reuse locally checked HBLogChartExtension.exists_chart_log_extension (blob 901818beaa1b4667f2df595a651cf9763b54b036; checkpoint 20261210-chart-extension-v3-accepted-checkpoint.json) for the compact extension, or its same group map with a fixed bump. It proves smoothness, NOT a uniform derivative budget. Here is that budget on the actual singleton profile.

For m_s<=6 slots with lower lengths L_b, write y_b=log(n_b/L_b), y in [0,log 2]^m_s. Choose the existing fixed bump equal to one on the entire closed rectangle and with support in the fixed ball of radius m_s+2. Define
 v(y)=(prod L_b)*exp(sum y_b).
 The compact weight F(y)=bump(y)*psi(v/R)*(1/log v)*smoothTransition(v/T-1)*smoothTransition((N-v)/H).
Here psi is the actual fixed dyadic-window profile nativeCutoff difference (bind actual definition); no arbitrary G factor asserted. If an original profile factor is also present, only use this derivation after supplying its mixed derivative bounds. The displayed rank-one profile is the actual HB chart weight after the preceding endpoint smoothing and rough projection; the rough projector stays in discrete slots, not in F. On bump support, v/R lies in a fixed compact positive interval by §4, so v>=c R>=c' T and log v>=c'' log N for sufficiently large N. Thus the reciprocal log is smooth there; extend outside this compact neighborhood if needed using the existing reciprocal-log extension (no singularity at v=1 on support).

For a multi-index a of total order d:
  partial^a v=v (d>=1);
  partial^a(1/log v)=(-1)^d*d!/(log v)^(d+1).
For any one-variable smooth h, partial^a h(v/K)=(s d/ds)^d h(s)|s=v/K. Derivation by induction and product rule gives sum_{j=0..d} S(d,j) s^j h^(j)(s), S(d+1,j)=j*S(d,j)+S(d,j-1), S(0,0)=1. For psi all needed derivatives bounded on fixed compact interval. For lower trim, derivative orders>=1 supported where v/T in [1,2], so every s^j h^(j) bounded by a fixed constant even if v/T is large elsewhere. Zeroth order <=1. For upper trim derivatives use s=(N-v)/H; each positive-order derivative of s is -v/H. On its transition support 0<=s<=1, v<=N hence |v/H|<=log^(B_e)N. Chain-rule induction (same Stirling recurrence on v/H with signs) bounds order d by C_d log^(B_e*d)N; outside transition derivatives vanish. Bump derivatives bounded on fixed support. Mixed Leibniz finite sum (fixed dimension <=6) yields
 sup |partial^a F| <= C_a log^(B_e*d)N.
This is an explicit sufficient bound, not an optimized one. Fixed log-coordinate chart windows with additional polylog derivative loss can be handled by adding their verified exponent, not by assuming arbitrary smoothness gives this uniform bound.

Use Fourier transform with exp(-2pi i t·y). Integrate by parts twice in each coordinate (compact support, no boundary terms), or apply product (1-(1/(4pi²))*partial_j²). The operator multiplies transform by prod(1+t_j²). With fixed support volume, all required mixed derivatives total <=2m_s, so
 |Fhat(t)| <= C log^(2m_s B_e)N * prod_j (1+t_j²)^(-1).
Consequently L1 <=C' log^(2m_s B_e)N; tail max |t_j|>L <=C'' log^(2m_s B_e)N/L for L>=1, via union and integral int_L^infty t^-2 dt=1/L. Fourier inversion is valid for the compact smooth function with integrable transform (bind existing source Fourier inversion, not a new axiom). At integer slots the exponential factor is product exp(2pi i t_b log(n_b/L_b)), of modulus one. Use exact finite-sum interchange with integrable Fhat. Sign and log scalar of HB retained outside the selected alpha.

## 6. Noncircular Fourier/SW quantifiers and tail payment

Normalize the single HB log slot by log(2L_b)>0 on nonunit blocks; log n_b/log(2L_b) lies in [0,1]. The unit log block is zero; no division by log 1. Other slots are rough one or rough truncated Mobius, with precise selected interval from ActualHBSelectedMediumRole.selected_medium_role_interval (checkpoint 20261210-checkpoint.json in mainline-c-f086-hb-selected-medium-role). After Fourier separation selected alpha is one such role times unit Mellin twist. For all t_b with |t_b|<=log^P N, its smooth factor variation on (U,2U] is <=2pi |t_b| log 2+1 (derivative of log n/log(2U) has integral <=1; for one/Mobius base smooth factor variation is only twist). Apply V32 SW for all subintervals and Abel summation; the SW constant is uniform over all these t once P fixed. Do not interpret Mellin frequency as the later common additive phase. Remaining HB roles' normalized coefficients are <=1; their convolution beta(m) bounded by d_r(m)<=tau(m)^(r-1) for r>=1 (each of first r-1 factors divides m), with exact complement dyadic ownership. r=0 unit delta. Restore the external HB coefficient (3,-3,1) and log scalar <=O(log N).

For Fourier tail, at each tuple use pointwise tail bound; aggregate signed discrepancy by triangle only for this deleted tail. With normalized HB coefficients and |rho|<=1, total absolute kernel for m<=C N,m!=N is <=sum d_6(m)[tau(|N-m|)+e(1+log D)]. V34 fixed mixed moments or Cauchy-Schwarz with fixed divisor moments give O(N log^J N) for one fixed J; m=N contributes <=D*d_6(N)=O(N^(theta+eps)) and the reciprocal-totient part. Use d_6>=d_r for r<=6 (pad unit slots). Restore log scalar and O(log N)^7 possible HB/order/complement dyadic chart count and O(log N)^3 modulus dyadic blocks (or use sharper existing counts). All are fixed polynomial losses, not number of arbitrary N-dependent theorem constants. For a requested final exponent A_0 select B_e first, then fixed P>A_0+2*6*B_e+J+20 (enlarge for actual fixed other profile losses). Set L=log^P N. Tail then pays the requested saving. For the retained family indexed by all N, actual charts, modes |t|<=L and admitted boxes, P is fixed. Prove UniformAuxiliarySW FOR EVERY SW exponent A with constants depending on this fixed P, by requesting untwisted A+P+3 and using V32. Only then invoke the original uniform RestrictedMediumTarget for this family at the stronger saving needed to pay L1 and fixed log losses. This avoids circularly choosing P after the medium estimate. No arbitrary per-mode constants; family may be infinite. Same common interval and additive phase of F041 still need its actual completion proof. Fourier normalization itself supplies no spectral saving.

## 7. Atomic handoff (proposed nodes, not compiled claims)

| ID | direct inputs | single output / unique derivation |
|---|---|---|
| HQ01 | actual selected HB U, fixed chart x | A=U*x^-zeta in original A interval, power comparison |
| HQ02 | actual endpoint monomials, HQ01 | four Medium numeric gates by the three exponent subtractions; reuse existing theorem |
| RP01 | actual trim and dyadic window | retained R>=cT, p>=cR |
| RP02 | RP01, z_R | W on primes equals W*J_R |
| RP03 | normalized VM support | removed mass only proper powers, abs<=1 |
| RP04 | divisor/phi bounds, RP03 | absolute signed power payment, separate m=N |
| RP05 | RP02–04, exact HB identity | same-rho rough VM chart, unchanged prime target |
| RP06 | prime divides product iff divides a slot | exact multiplicative rough projector on all HB roles |
| EP01 | H, original inclusive cap | smoothTransition upper endpoint difference support |
| EP02 | harmonic sum and m=N split | exact signed endpoint reserve |
| SC01 | retained dyadic block and complement owner | fixed cR<=UV<=CR |
| SC02 | SC01 and log ratio | common rough threshold in x window |
| LJ01 | fixed group map, retained rectangle | compact log profile, exact arithmetic-point equality |
| LJ02 | chain rule on v | mixed derivative v and reciprocal log formulas |
| LJ03 | product rule induction | Euler/Stirling derivative identity |
| LJ04 | actual native window, lower/upper trim | derivative budget for each actual factor |
| LJ05 | LJ02–04 and fixed bump | uniform full mixed-jet bound |
| LJ06 | compact integration by parts | product Fourier decay |
| LJ07 | integral bound and inversion | explicit L1 and tail |
| SW01 | actual selected role, normalize log | one-bounded alpha with actual interval |
| SW02 | SC02 and V32 rough untwisted SW | SW for all subintervals (classical input binding pending) |
| SW03 | fixed frequency P, Abel summation | uniform Mellin-twisted auxiliary SW |
| SW04 | remaining HB roles, exact ownership | beta divisor power bound |
| FT01 | LJ07, V34 fixed moments, separate m=N | absolute discarded Fourier tail payment |
| FT02 | fixed P before family and SW exponents | noncircular application of uniform M, conditional on M |
| FT03 | FT02 and actual fixed tensor coefficient | signed ordinary PP (OPEN analytic/geometry binding) |

The new derivations RP/EP/SC/LJ/SW and FT01–02 specify the rank-one *source side*; no new Lean theorem or compiled receipt. Need exact source parameter/trim/nativeCutoff binding and recorded classical inputs, actual fixed group tensor and full whole-box licenses (including W and both signs), actual long/medium estimates and common spectral completion (F041/F043). V11/12 rounded count route remains distinct from sharp jointPresievedSigma. The H248 recurrence, seed, switched K0 and n48 terminal remain as V19/V22/V23/V25/V26/V35, with actual count licenses and certificate semantics open. Do not broaden F086 into solving all of F041. DESIGN_OPEN / construction LOCKED. No new axiom/sorry/admit/native_decide/unsafe.
