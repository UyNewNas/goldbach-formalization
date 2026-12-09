# F043: pay the below-conductor deep part by existing low projection (mathematical derivation)

Baseline 936d132e73b23518be0934e365832ac0a7cc9f2f; active S1 b=3/4, frozen F043 shared with S2. This completes the mathematical argument for a narrower residual cut, NOT a Lean-accepted supplier. It develops the complement route already proposed in f043_low_projection_20261209/README.md, rather than claiming that idea as new. No new external input or modification of rho, owner bank, original tags, eligibility, alpha/beta rows, or quantifier order.

## Exact actual scope and reuse

Real consumer: checked_wide_brun_upper_from_signed_deep_physical_tail, with R=floor(sqrt(N)/log(N)^2097177), D=floor(N^(191/384)), P=17, S=floor(log(N)^Bexp), H=middleDivisorCutoff N ζ κ, J=max(S,H), W=nearWidth N, T=farBetaThreshold P N. The physical cap is Q=floor(N^(3/5)). Bexp is fixed as in the existing consumer. Use the original signed aggregation from P3BActualFarLowBetaDeepPhysical, not an arbitrary coefficient family. Source boundary: frozen 1106 coefficient-appendix.tex, coef:large-conductors / coef:rough-SW / coef:prime-product-insertion; existing actual F041 applicability and matching density are unchanged.

Accepted sources and their exact reuse:
- eventually_owner_lowBeta_lowProjection_logAccuracy: P=17 gives full low projection at R with owner pool N/log^19, uniform in T.
- eventually_modeHighFarSmallDivisor_logAccuracy and eventually_modeHighFarMiddleDivisor_logAccuracy: both universal in conductor cutoff and physical cutoff AFTER constant and eventual N, so instantiate at conductor 1 and R, and physical D'=max(D,R). P=17 and the same original Bexp, T, row, etc.
- highDiscrepancy_eq_productKernel, highNearProduct_pool_le, highExactProduct_norm_le: reuse for lowBetaAtom d T, whose coefficient pointwise bound is inherited; no new deep-kernel absolute majorant is necessary for this route.
- ownerError_le_active_pool, ownerBank_card, modeScalar_norm_le_log_sq, conductor_log_payment.

## Pointwise exact identity

For fixed N,q and original owner d, denote C_e=lowBetaFarCentered N q e W d T. Define F(c,I) as the original centered sum over f|q, f>c, e|f in interval I, including 1_{(N,q)=1}/phi(q) and mu(f/e) phi(e) C_e. Let small(c)=F(c,e<=S), middle(c)=F(c,S<e<=H), and L_far be the far restricted low-conductor projection 1<cond<=R. For q>R>=1, every J<e<=R is proper in q and e>1. All multiples f of such e have f>1, and sum_{e|f|q}mu(f/e)=0. Therefore

    F(R,J<e<=R) = - [F(1,J<e<=R)-F(R,J<e<=R)].

This equality means the left high-f sum equals the negative low-f sum, not a useful estimate until the low sum is identified. Since low f<=R implies e<=R, its complete e-range partitions into e<=S, S<e<=H and e>J (valid even if H<S). Exact centered character expansion at cutoffs 1 and R gives

    F(R,J<e<=R) = - L_far
      + small(1)-small(R) + middle(1)-middle(R).

For q<=R the original below-conductor contribution is zero (no f>R). Hence at the mode level, retain the exact old D mask on the left and use D'=max(D,R) on ALL right terms. This step does not require the physical cutoff to be a constant across N: small and middle suppliers are uniform in D. Both sides use the same signedSmall, owners, cells, tags and eligibility. No assumption of separate cancellation between original signs.

## Pay the low-f far projection, not the deep band via large sieve

The conductor-1 Dirichlet character is principal. At R>=1, L_full=highDiscrepancy 1 N (lowBetaAtom d T) q - highDiscrepancy R N (lowBetaAtom d T) q = lowDiscrepancy R N (lowBetaAtom d T) q. Its absolute owner pool is already paid. Split the full product into exact x=N, nonzero near |x-N|<=W, and far. For each of the two high cutoffs:
- Exact: highExactProduct_norm_le and divisor_pow_subpower 12 at .01 give a total q-pool O(N^.61), since Q<=N^.6.
- Nonzero near: highNearProduct_pool_le and its existing actual coefficient proof give O(N^.92 log^4 N), as in eventually_modeHighNearAbove_logAccuracy's owner calculation. The same alpha and carriers and beta divisor-power bound hold for lowBetaAtom; use these owner-level suppliers, not a false identification of the truncated atom with an original Row.
- Far difference is L_full minus the differences of the two near pieces. Thus L_far owner pool is O(N/log^19 N), by the existing power/log payment (N^.92 log^4 N = o(N/log^19 N)). Constants uniform in T and owners, fixed before N.
- Aggregate using the existing active pool and cutoff D': at most 13 owners, mode scalar <=36 log^2 N. Therefore the signed L_far mode is O(N/log^17 N).

Taking norms in the exact mode identity, the four small/middle terms are already paid at P=17. Consequently the actual below-conductor deep mode is O(N/log^17 N) at the same width and for the original parameters. This is a proof on paper of that necessary analytic slice. No need to extend BDH from H to R and no need to compile the previous standalone DeepKernel candidate for this argument.

## Remaining physical term: full exact coprime discrepancy

The accepted modeHighFarDeepDivisorAbove_eq_below_add_physical already identifies the other part as C_q at q>max(D,R,J), with N-unit mask. Restore only its near product (including exact x=N) directly, if desired. Its kernel is 1_{(N,q)=(x,q)=1}(1_{q|x-N}-1/phi(q)). For x!=N, sum over q<=Q of its absolute value is <=tau(|x-N|)+sum_{q<=Q}1/phi(q); the latter <=max_{q<=Q}tau(q)*(1+log Q) by q/phi(q)<=tau(q). For x=N the kernel is bounded by 1 for every q. Using actualProductCoefficient_norm_le on lowBetaAtom, divisor_pow_subpower at .01, and W<=N^.9, these near contributions are O(N^.92(1+log N)+N^.61) in the owner pool. Actual mode aggregation costs 13*36 log^2 N. Thus the full physical term and far physical term are equivalent at N/log^17 accuracy. For fixed Bexp and original ζ,κ, eventually R>J and R>D (positive exponent gap 1/384 vs fixed log power for D). Retaining max(D,R,J) in the Lean adapter avoids needing this optional simplification.

The remaining genuine analytical obligation is the original signed full physical discrepancy on the actual uncovered non-Brun cells, with the same lowBetaAtom and q>max(D,R,J), q<=Q. No estimate for it is proved here. Existing F041 regular-cell NumericGates exclude these cells; ordinary positive large sieve incurs f sqrt(UV) at the top, and the previously accepted Full87 cover obstruction remains. Do not claim that removing the below part proves F043.

## Smallest next Lean acceptance

Only the direct adapter: low projection far transfer at owner-level, exact below identity with D'=max(D,R), reuse the four paid mode estimates, apply to actual signed deep physical consumer. The prior candidate DeepKernel.lean remains SOURCE_ONLY and is optional for this route, do not delete. No new generic helper layers or full recompilation. The exact remaining consumer should take the physical term only after this bridge is checked.

## Regression actually run in local Python (not proof or new certificate coverage)

```python
from fractions import Fraction as F
from math import gcd
from random import Random
Q=160
ds=[[] for _ in range(Q+1)]
for e in range(1,Q+1):
    for q in range(e,Q+1,e): ds[q].append(e)
phi=[0]+[sum(gcd(i,q)==1 for i in range(1,q+1)) for q in range(1,Q+1)]
mu=[0]*(Q+1);mu[1]=1
for q in range(2,Q+1):mu[q]=-sum(mu[e] for e in ds[q] if e<q)
rng=Random(4312); checked=0; nonzero=0
for _ in range(300):
    N=rng.randrange(2,500); x=rng.randrange(1,1000)
    R=rng.randrange(1,Q+1); S=rng.randrange(0,Q+1); H=rng.randrange(0,Q+1); J=max(S,H); D=rng.randrange(0,Q+1)
    for q in range(1,Q+1):
        def part(lo,hi,pred):
            if gcd(N,q)!=1 or gcd(x,q)!=1:return F(0)
            return F(sum(mu[f//e]*(phi[e]*int((x-N)%e==0)-1) for f in ds[q] if lo<f<=hi for e in ds[f] if pred(e)),phi[q])
        below=part(R,q,lambda e:J<e<=R) if q>D else F(0)
        low=part(1,R,lambda e:True)
        small=part(1,q,lambda e:e<=S)-part(R,q,lambda e:e<=S)
        middle=part(1,q,lambda e:S<e<=H)-part(R,q,lambda e:S<e<=H)
        rhs=-low+small+middle if q>max(D,R) else F(0)
        assert below==rhs,(N,x,R,S,H,D,q,below,rhs)
        checked+=1;nonzero+=below!=0
print(checked,nonzero)
```
Actual output: 48000 151. Includes non-squarefree q and both S/H orders. Not asymptotic evidence.

## Terminal delta / blockers

P1 session terminated; Slava, P2, P3, P4 returned HTTP 429. No new Lean compilation or axiom result available. Previous candidate result remains unknown. New mathematical slice paid on paper, new accepted Lean nodes 0, certified finite coverage 0, original F closure 0, S1 root closure 0. Before: joint below+physical tail. After mathematical derivation: physical tail only, with necessary Lean adapter still unverified. F041 actual applicability and matching density unchanged. No scope expansion, no new hypotheses, no cache deletion. Reuse existing estimates rather than implement a new deep centered kernel majorant; remaining formal cost is adapter and targeted replay, analytic physical cost unknown.
