# F086 V74 — correct the rank-seven residual gap and build the rough-only compact continuation

Baseline V73 commit 33b97701712c47d4e368a758461b3ab606b38b62 on codex/mainline-c-f072-20261201. DESIGN ONLY. Preserve the 1106 arithmetic target, E=false, ALL16, H248, n48, B48, K1, original Full87 and original parameter order. No Lean implementation/build, new axiom, external theorem, numerical replay, branch merge or widened arithmetic goal in this round.

## 0. Two mandatory corrections to V73

### 0.1 The seventh odd test gives r>t, not r>2t

Write the decreasing rank-eight history in normal order as p1>...>p8 and ti=log_N(pi). Let c7 be the exponent actually used by the policy at the seventh odd test, and c8 the exponent frozen for continuation after rank eight. The exact upper Rosser rank-seven test at its smallest prime is

  p1 p2 p3 p4 p5 p6 p7^3 < N^c7,

hence

  c7 > t1+...+t6+3t7.

If c8>=c7, the residual exponent after p8 is

  r = c8-(t1+...+t8)
    > 2t7-t8
    >= t8.

Thus the legal quotient satisfies r/t8>1, but it need not satisfy r/t8>=2. The diagonal r/t8 -> 1 is real. Do not use V73's proposed 2t8<=r or its compact set with that condition. A separate kappa-thin diagonal strip is required below.

The exact finite predicate to consume is ordinaryRosserPrefixAdmissible false Q [p7,...,p1], unfolded at the last upper-admissibility prime. RosserShortPrefixAdmissibility.lean already displays the four- and five-label cases; add the rank-seven extraction lemma directly from UpperAdmissibleSet. Do not infer the cube inequality from an informal “accepted odd rank” label.

### 0.2 The continuation carrier is [w,y), not all primes below y

The actual rough universe is defined by RoughPrimeUniverse.lean:

  p prime, p not dividing N, w <= p < z.

In the original proof w=N^(beta^2) and z=N^rho0. By contrast, ActualSmallRosser.lean defines actualSmallPrimeFinset N cap y by p<y, with no lower bound p>=w. Consequently actualSmallRosserPlusDensity N cap y L is a sieve on every target-deleted prime p<y, including p<w. It is NOT, by itself, the exact continuation after a rank-eight prefix of the rough carrier [w,y).

Do not use V73's actualSmallRosserPlusDensity quotient theorem as an exact identity for that continuation. Either prove an exact convolution identity that restores the already separated small-prime factor, or define and analyze the genuine rough-only residual sieve. V74 takes the second route. This is the key source correction.

## 1. Exact rank-eight policy split and residual variables (R74-01..04)

For an actual common rank-eight prefix h=(p1,...,p8), put

  P_h = product_{i=1}^8 pi,     t = log_N(p8).

Let cR(h) be the raw Full87 continuation exponent. The historical raw dispatch gives exactly:

- if ownerAtPrefix N pre = none, cR is currentSixthExponent at the sixth ancestor;
- if ownerAtPrefix N pre = some c, cR is newCap c (point8 N pre).

These are policy_outside and policy_selected in P4AOriginalFull87CompleteSixthDispatch.lean at ff513c764101b4fdbbdff56e45d8d7b07f66069b.

Let cF(h) be the finite licensed-parent continuation exponent:

- no owner and inactive: cF=cR;
- no owner and active: cF=cap6=protect n originalSeed currentSixthExponent;
- owner c inside trim c delta: cF=finiteCap n c point8;
- owner c outside trim: the finite policy inherits cap6.

These are the actual selectedCap/eighthContinuation branches in P4AOriginalFull87FiniteEighthPolicy.lean and P4AOriginalFull87FiniteParentPolicy.lean at 3dbe8986cd1613ab1e56bcd1a0ee12737e7b3652. Preserve the finite parent policy's actual active/inactive guards; never replace them by a newly evaluated rounded guard.

For X in {R,F}, define

  rX(h) = cX(h) - log_N(P_h).

The residual level is N^(rX), and the residual rough prime interval is [N^(beta^2), N^t). The exact continuation density to be constructed is

  Rplus_N(beta^2,t,rX)
    = reciprocal-totient density of the upper Rosser weight
      on divisors of product_{N^beta^2 <= p < N^t, p prime, p not|N} p,
      at level N^(rX).

Its Euler product is

  Vrough_N(beta^2,t)
    = product_{N^beta^2 <= p < N^t, p prime, p not|N}
        (1 - 1/(p-1)).

The exact product factorization is

  V_N(N^t) = V_N(N^beta^2) * Vrough_N(beta^2,t),

where V_N(x) denotes the target-deleted product over p<x. The small-prime factor Bplus/Bminus from V70 remains outside this rough-only residual. For the positive upper channel, the post-rank-eight contribution is Bplus * g_N(P_h) * Rplus_N(...). Do not silently absorb Bplus into Rplus.

### R74-01: exact residual implementation interface

Inputs:
- actual roughPrimeUniverse membership and ordered suffix;
- the exact raw/finite policy split above;
- the prefix level cX and prefix product P_h;
- actualSmall/rough prime target deletion and the fixed small factor Bplus/Bminus.

Output:
- a definition actualRoughRosserPlusDensity N cap w y L and actualRoughEulerProduct N cap w y;
- exact equality of this density with the ordinary upper-Rosser mainSum on the suffix rough carrier;
- exact equality mainSum = Vrough + suzukiActualT for that carrier, by the general UpperRosserSuzukiExactBridge, not by replacing [w,y) with [0,y);
- exact rank-eight factorization of all later positive exits into g_N(P_h) times this rough-only residual;
- enumeration cap condition y<=cap.

This is a new adapter. The generic exact source is subfish-zhou/goldbach-lean MathlibNt/SieveTheory/UpperRosserSuzukiExactBridge.lean at 09b97db5764ade1246bfb77206baa1b124760958. The existing actualSmallRosserPlusDensity is not the adapter.

### R74-02: active cap and residual floors

Reuse V72 P72-01..03 and bind them to both actual policies:

- active actual raw sixth cap <= Lambda=153/256;
- inactive histories are unchanged between raw and finite policies;
- protect error gives raw-current - 2*width(n) < cap6 <= raw-current;
- selected raw eighth cap newCap <= Lambda;
- selected finite eighth cap finiteCap lies within 2*width(n) of newCap;
- on trim, finiteCap_licensed and source_current_le_comparison put finiteCap strictly above its inherited cap6; raw newCap is also above the raw sixth cap;
- all actual common rank-eight histories inherit the finite positive third-seed floor b0, and the nested rank-one/three/five/seven cube tests give rX >= r0=b0/81 for every active continuation cap.

For a common rank-eight history both policies have passed their own rank-seven odd test. The continuation cap cX is at least the cap c7,X used at that test. Therefore rX>t, by 0.1. Do not strengthen this to a fixed multiplicative gap.

For an inactive no-owner history raw and finite policies agree exactly, so it contributes zero to the comparison and needs no Lambda bound. Every nonzero cap comparison is active and has 0<rX<=Lambda.

### R74-03: cap closeness, and the one branch that is not close

On a common rank-eight prefix:

- no owner, active: |cR-cF|<2*width(n), by cap6_eq_protect and protect_error;
- owner c inside trim: |cR-cF|<2*width(n), by downCap_error for finiteCap;
- owner c outside trim: cF inherits cap6 while cR uses newCap. No small cap-gap claim is valid; pay this domain by the source-strip estimate in R74-07;
- no owner, inactive: cR=cF.

For trimmed owners, finiteCap_licensed also gives finiteCap>comparison+delta/2, while source_current_le_comparison gives currentSixthExponent<=comparison. This proves the finite continuation does not fall below the actual inherited tests. Retain the exact source_active / supported third-history adapter; source membership alone is not a substitute for it.

### R74-04: exact full-tree partition at rank eight

The raw and finite parent policies agree through rank four. The only earlier possible first disagreements are odd ranks five and seven; even ranks retain by policy_even. Partition every full-tree word by its unique first disagreement:

1. it diverges at rank five or seven, in which case assign its entire descendant subtree to the early-divergence ledger; or
2. both policies reach the same rank-eight prefix, in which case assign the post-rank-eight difference to the common-frontier residual term.

Prove the exact finite partition identity before estimating it. The early-divergence subtree includes all of its later exits and terminal mass; do not pay only the first stopped coefficient and then forget its descendants. Reuse V72 P72-04/05 for the beta-independent rank-five/rank-seven strip payment. The new common-frontier term is

  sum_{h in commonRank8}
    g_N(P_h) * Bplus *
      (Rplus_N(beta^2,t,rR(h)) - Rplus_N(beta^2,t,rF(h))).

The same identity is required separately for any other signed channel that the final F086 density statement consumes. No rank-eight state may be counted twice.

## 2. Uniform rough-only upper bound and the small-last tail (R74-05..06)

The general Suzuki all-depth theorem applies to any BoundingSieve S once its dimension-one local-product bound is supplied. For the rough-only sieve, obtain that local bound by constructing its BoundingSieve and transferring the existing dimension-one bound from the full p<y carrier using HasDimensionOneLocalProductBound.mono. Its supported primes are a subset of p<y, and all are below the nat-ceil Suzuki cutoff because p<y=N^t<=D^(1/s).

Here D=ceil(N^r), s=r/t, and r>=r0. On t>=a, r<=Lambda, hence s<=Lambda/a. Uniformly over all depths and all rough carriers:

- sourceSigma(D,16) eventually exceeds Lambda/a;
- the errorEnvelope perturbation (1+s^16/log D)^s is uniformly bounded and tends to 1;
- H.T plus/minus are bounded on the fixed compact s-range by their actual continuity;
- for s>=S0, the genuine source tail satisfies Tplus(s)<=Q(s)<=C*s*exp(-s), from suzukiProposition118SourceQ_eventually_le_mul_exp and nonnegativity.

The exact bridge and finite-source nonnegativity give

  0 <= Rplus_N - Vrough
     <= Vrough * (F(s)-1 + epsilon_N),

with epsilon_N->0 uniformly in depth and in s on every fixed bounded range. Since F(s)=1+Tplus(s), the large-s excess is <=Vrough*C*s*exp(-s).

For bounded s in (1,Lambda/a], the same all-depth theorem gives a uniform crude bound Rplus_N<=M_a*Vrough. The bound M_a is finite: on 1<s<=3 use s*Tplus(s)=A-s, so F(s)=A/s; on 3<=s<=Lambda/a use Tplus<=Q<=C*s*(H.T plus+H.T minus) and continuity of H.T on that compact interval. This bound is what pays diagonal and untrimmed strips; do not attempt to apply a compact quotient theorem at s=1.

The small factor satisfies Bplus<=3/2*V_N(N^beta^2) once the V70 small-density error is <=1/2. Hence

  Bplus * Vrough_N(beta^2,t) <= 3/2 * V_N(N^t).

This restores the missing presieve factor in every tail estimate.

### R74-05: small-last tail

Every source-owned rank-eight prefix has t>53/13824 by source_basic for all 87 cells. Choose

  0<a<min(rho0, 53/13824, r0/S0).

Then t<a implies ownerAtPrefix=none. On this tail, inactive prefixes agree exactly; active prefixes use raw currentSixthExponent and protected cap6. Bound the absolute difference by the sum of the two nonnegative residual excesses. The common Vrough base cancels.

The actual rough universe also gives t>=beta^2 because p8>=w=N^(beta^2). For fixed beta>0, eventually loglog(N)^(-2)<beta^2; there is no ultra-small t<loglog(N)^(-2) subrange. For every nonempty dyadic band u_j/2<t<=u_j, u_j=a*2^(-j), its lower prime exponent is at least beta^2/2. The explicit error bound in ActualPrimeReciprocalMass.lean is therefore uniform across all nonempty bands.

Using the actual target-deleted reciprocal-prime mass:
- the last-prime band has mass <=log(2)+o(1);
- each of the first seven primes, being >=p8, has mass <=C*(1+log(2*rho0/u_j));
- normalized residual excess per prefix is <=C*t^(-2)*exp(-r0/(2t)).

Thus

  E_tail(a) <= C * sum_{j>=0}
    u_j^(-2) * exp(-r0/(2*u_j)) *
    (1+log(2*rho0/u_j))^7,

and E_tail(a)->0 as a->0. The sum may be extended below beta^2 because those bands are empty. This bound is independent of beta in its limiting value, so a is chosen before beta.

## 3. Compact region: diagonal, source trim and cap continuity (R74-07..10)

Fix a<t<=rho0. The parameter pair (r,t) has r0<=r<=Lambda and r>t, but it can approach r=t. The compact quotient theorem from ActualRosserResidualDensity.lean is legal only on a compact set strictly separated from r=t. Use a second cutoff kappa>0.

### R74-07: diagonal strip

For each policy X define

  Diag_X(kappa) = { h : 0 < rX(h)-t(h) < kappa*t(h) }.

Outside Diag_R union Diag_F, both ratios satisfy rX/t>=1+kappa. The difference rX-t is

  cX(h) - (t1+...+t7+2*t8).

Every actual cX is a finite maximum/piecewise-affine candidate, or a finite protected/down-rounded mesh value. Thus the diagonal strip is covered by a finite union of affine slabs 0<L(t1,...,t8)<kappa*rho0. Constant positive pieces are empty once kappa is below their finite positive minimum; constant zero/negative pieces cannot enter a strict positive slab.

On the compact box [a,rho0]^8, for any nonconstant affine L=c0+sum ci*ti and any j with cj!=0, Fubini gives

  integral_{0<L<h} product_i(dt_i/ti)
    <= h*(rho0-a)^7 / (a^8*|cj|).

The existing ActualPrimeReciprocalMass, LogPrimeBoxIntegral and LogPrimeBoxMesh suppliers turn this into the same limsup bound for the target-deleted product weights g_N(P)=product_i 1/(pi-1). Dropping order/distinctness only enlarges this nonnegative majorant.

Consequently the normalized diagonal contribution is <=C_a*kappa, using the crude uniform Rplus<=M_a*Vrough and Bplus*Vrough<=3/2*V_N(N^t). This is the missing payment for r/t approaching one. No assumption r/t>=2 is permitted.

### R74-08: untrimmed source strip

For owner c, trim c delta requires:
- the original history core delta;
- every exact source rowValue >=delta;
- every original actionSlack >=delta.

On Source c, the corresponding core, row and action margins are strictly positive. Therefore

  Source c \ trim(c,delta)
    subset finite_union_{L in A_c} { 0<L(t1,...,t8)<delta },

where A_c is the finite family of affine pieces of the core slacks, rowValue functions, newCap-comparison, newCap-prefixSquare, newCap-selectedSquare and the other exact action margins. The max/min/if expressions are reduced to their finite affine pieces; do not treat an equality face as a full-dimensional strip.

There are exactly 87 source cells and finitely many rows/action margins per cell. Apply the same affine-slab prime-mass lemma in dimension eight. For fixed a and the original raw source data,

  limsup_N sum_{h in union_c(Source c \ trim(c,delta))}
      g_N(P_h) <= C_untrim(a)*delta.

The crude upper bound M_a and Bplus*Vrough<=3/2*V_N(N^t) pay the full raw-versus-inherited continuation on this set. No cap-closeness assertion is used here.

### R74-09: compact rough-only quotient away from both boundaries

The existing compact theorem for actualSmallRosserPlusDensity is not the required theorem: it has prime support p<y, whereas the continuation has p in [N^beta^2,N^t). Build the exact interval version.

For fixed beta>0, epsilon>0, a>0, kappa>0, define the compact legal set

  K(a,kappa,beta,epsilon) =
    { (r,t):
        r0<=r<=Lambda,
        max(a,beta^2+epsilon)<=t<=rho0,
        (1+kappa)*t<=r }.

On this set prove, uniformly over all enumeration caps y<=cap,

  | Rplus_N(beta^2,t,r) / Vrough_N(beta^2,t)
       - suzukiContinuousUpperFactor(r/t) | < eta.

This is the rough-interval analogue of ActualRosserCompactLimits.lean:
1. define the actual interval prime carrier p in [N^beta^2,N^t), retaining p not dividing N;
2. re-use the exact upper-Rosser finite mainSum bridge and the same source-series/local-neighborhood proof;
3. replace the old one-dimensional prime mass by ActualPrimeReciprocalMass on [beta^2,t];
4. use LogPrimeBoxIntegral and LogPrimeBoxMesh for the finite-dimensional local boxes;
5. take a finite subcover of K(a,kappa,beta,epsilon).

The lower boundary t=beta^2 is deliberately excluded: there the rough interval can be empty or have vanishing logarithmic width, so no uniform quotient limit is asserted.

On the accepted cap-close region, |rR-rF|<=2*width(n). Uniform continuity of F(s)=suzukiContinuousUpperFactor(s) on [1+kappa,Lambda/a] gives a modulus omega_{a,kappa}(2*width(n)). Since Bplus<=3/2*V_N(N^beta^2) and V_N(N^beta^2)*Vrough=V_N(N^t), the normalized accepted contribution is bounded by

  Q_a * (2*eta + omega_{a,kappa}(2*width(n))),

where Q_a is the eighth-prefix reciprocal-prime mass, bounded by (C+log(rho0/a))^8. This handles:
- no-owner active prefixes by cap6_eq_protect;
- owner prefixes inside trim by downCap_error;
- inactive no-owner prefixes exactly (zero difference).

### R74-10: near-presieve boundary

The compact rough quotient theorem cannot include t=beta^2. Pay

  Boundary(beta,epsilon) =
    { h : beta^2 <= t(h) < beta^2+epsilon }

by the crude uniform all-depth bound M_a and the affine-slab prime-mass lemma in the t8 coordinate. Its reciprocal-prime mass is at most

  (log(1+epsilon/beta^2)+o(1)) *
  (C+log(rho0/max(a,beta^2)))^7.

For fixed beta this tends to zero with epsilon. Choose epsilon only after beta is fixed. If beta^2>=rho0, the rough carrier is empty and this branch is vacuous.

## 4. One total budget and original parameter order (R74-11)

The rank-five/seven early-divergence term is already bounded by V72 P72-05 with a beta-independent fixed constant. Combine it with the new terms; do not give each invoice a fresh full u.

A sufficient total error ledger is

  E_total <=
    E_early(delta,width(n))
    + E_tail(a)
    + C_a*kappa
    + C_untrim(a)*delta
    + Q_a*(2*eta+omega_{a,kappa}(2*width(n)))
    + C_{a,beta}*epsilon
    + E_other_original,

and require the sum, not each individual term, to be <= the single original reserve u.

Respect the manuscript order:
1. fix original coarse data and positive reserves;
2. choose a and kappa, then delta and n (with 4*width(n)<delta), so the beta-independent tail, diagonal, untrim and early-strip allocations fit;
3. choose beta in the original coefficient/small-density order;
4. choose epsilon after beta to pay the rough lower-end boundary;
5. apply the rough compact quotient theorem with eta and its N-threshold;
6. choose the original endpoint mesh tau last.

The compact quotient theorem's threshold may depend on beta and epsilon; that is acceptable after those parameters are fixed. The affine strip constants for the rank-eight source and diagonal slabs must not depend on beta.

## 5. Exact new atoms and remaining blockers

The following are the only new local proof atoms for this V74 stage:

| ID | Inputs | Required output |
|---|---|---|
| R74-01 | actual rough universe, raw/finite policy definitions | exact rough-only residual density and rank-eight factorization |
| R74-02 | ordinary upper rank-seven predicate, monotone continuation cap | r>t and the correct residual coordinates |
| R74-03 | cap6 protect, finiteCap rounding, actual source licenses | exact cap-gap cases and active Lambda bound |
| R74-04 | rough BoundingSieve, local-product bound, Suzuki source contract | uniform all-depth crude bound and exponential excess tail |
| R74-05 | source_basic, rough lower cutoff beta^2, ActualPrimeReciprocalMass | beta-independent small-last tail E_tail(a) |
| R74-06 | actual source trim/core/row/action definitions | finite affine cover of Source\trim |
| R74-07 | finite piecewise-affine raw/finite caps | finite affine cover of the diagonal strip |
| R74-08 | rough prime interval [N^beta^2,N^t), compact legal K | two-sided rough-only quotient compact theorem |
| R74-09 | beta fixed, t near beta^2 | presieve-boundary strip payment |
| R74-10 | V72 early ledger plus common rank-eight frontier | exact first-divergence partition and single-budget sum |

Still open after these local atoms:
- source-to-compiler binding for the complete 87-cell row/action dictionary and the finite parent policy;
- actual H248/B48 raw certificate lookup and independent receipt verification;
- F037 final raw/finite full density and physical coefficient realization;
- F041/F043 same-rho signed PP; the positive upper residual estimate does not prove the signed long-polynomial estimate;
- final F086 root closure and Lean kernel acceptance.

## 6. Status

V74 resolves the correct local geometry: the rank-seven condition gives r>t, the diagonal must be paid as a thin affine strip, and the residual sieve must retain the actual lower rough cutoff beta^2. V73's all-primes-below-y residual identity and 2t claim are superseded by this correction.

The rough-only exact residual adapter and its compact quotient theorem are not yet implemented or kernel checked. This is a complete next-stage proof specification, not a completed F086 proof.

  blueprint_version: 74
  design_complete: false
  construction_ready: false
  kernel_accepted: false
  original_arithmetic_target_preserved: true
  new_axioms: 0
  new_numerical_tables: 0
