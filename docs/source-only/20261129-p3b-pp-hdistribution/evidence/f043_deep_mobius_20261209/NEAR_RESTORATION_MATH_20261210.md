# F043: joint deep Möbius tail, full-product restoration
2026-12-10. Baseline b99461f193498a9d6da47549a71fbc2c1f96c0f6. S1 b=3/4; shared original analytic requirement unchanged. Mathematical reduction, NOT a compiled Lean supplier.

## Actual consumer and exact cut

The source anchor is ba6ec11d800eccc54406490631895e174de85766, paper/source/modules/distribution-prime-product-completion-20261010.txt, section 1 (exact coprime mean and same rho). The consumer is checked_wide_brun_upper_from_signed_deep_physical_tail in SignedDeepPhysicalApplicationCheck. The existing identity modeHighFarDeepDivisorAbove_eq_below_add_physical identifies its joint signed tail with modeHighFarDeepDivisorAbove. In that actual mode, set S=max(floor(log(N)^B),middleDivisorCutoff N ζ κ), W=nearWidth N, T=farBetaThreshold P N. Keep R, D, physical modulus cap N^(3/5), original owner bank, actual signedSmall, tags, eligibility and scalar unchanged. The following only removes the moving far-product indicator for the next analytic attempt. It does not pay the full-product estimate.

For q>=1 define the exact restricted centered kernel

    K(R,S,N,q,x) =
      1_{gcd(N,q)=gcd(x,q)=1}/phi(q)
      * sum_{f|q, f>R} sum_{e|f, e>S} mu(f/e)
          * (phi(e)*1_{x=N mod e} - 1).

By expanding lowBetaFarLargeDivisor and lowBetaFarCentered (P3BActualFarLowBetaCentering, P3BActualFarLowBetaDeepMode, P3BActualFarLowBetaDeepPhysical), the original per-owner far tail is sum_{|nm-N|>W} alpha(n) lowBeta(m) K(R,S,N,q,nm). Define the full tail by dropping only this product restriction. The difference is exactly the near sum including nm=N. All other gates stay identical. This is valid even when S>R; no need to assume a relation between the two cutoffs.

## New mathematical bound for the actual restricted centered kernel

Write t(q)=tau(q), h=|N-x| and H_Q=sum_{1<=q<=Q} 1/q. For every q>=1, by triangle inequality and |mu|<=1, each internal divisor appears at most t(q) times, hence

    |K| <= t(q)/phi(q) * (sum_{e|q, e|h} phi(e) + t(q)).

This envelope drops only nonnegative terms after taking the norm; it is not an assertion of a comparison between two signed kernels. For h>0 use q/phi(q)<=t(q) (Euler product: each p/(p-1)<=2<=a+1), phi(e)<=e, and M_Q=max_{q<=Q} t(q)^3. Then

    sum_{q<=Q} |K|
      <= M_Q * [sum_{e|h} e * sum_{q<=Q,e|q} 1/q + H_Q]
      <= M_Q * (t(h)+1) * H_Q.

Indeed e*sum_{q<=Q,e|q}1/q = H_floor(Q/e) <= H_Q. For h=0 handle the exact product independently, using sum_{e|q}phi(e)=q and t(q)<=q:

    |K(R,S,N,q,N)| <= 2*t(q)^2.

Thus sum_{q<=Q}|K(R,S,N,q,N)| <= 2*Q*max_{q<=Q}t(q)^2.

For Q=floor(N^(3/5)), W=floor(N^(9/10)), N>=2, use the already available divisor_pow_subpower with exponent 1/100 for powers 1,2,3,12 and actualProductCoefficient_norm_le on the beta-truncated atom (|alpha|<=1, |lowBeta|<=tau(m)^11). For 0<h<=W there are at most 2W products, 0<x<=2N, and |coefficient(x)|=O(N^(1/100)); t(h)=O(N^(1/100)), M_Q=O(N^(1/100)). Their combined near contribution is O(N^(93/100)*(1+log N)). For x=N the contribution is O(N^(62/100)). All constants are uniform in R,S,T and owner; the actual owner licences supply the stated coefficient bounds. The sum of absolute near discrepancies over the physical pool is therefore O(N^(93/100)*(1+log N)). Apply ownerError_le_active_pool to the exact near discrepancy with the original D gate; ownerBank_card<=13 and modeScalar_norm_le_log_sq<=36*log(N)^2 give O(N^(93/100)*log(N)^3) for N sufficiently large. For each fixed P this is O(N/log(N)^P), by existing conductor_log_power_le and conductor_log_payment with power gap 7/100. In particular P=17 suffices. No extra assumption, change of rho, new arithmetic theorem, or larger modulus support.

Consequence: the signed far-deep estimate consumed by the actual terminal and the corresponding signed full-product deep estimate are equivalent as eventual O(N/log(N)^17) estimates with possibly different constants, by the same uniform error and the triangle inequality in both directions. Preserve cancellation between below-conductor and physical-boundary pieces of the full tail. This removes the moving near exclusion as an analytic obstruction. It does NOT establish the full deep estimate, F043, F041 or hUpper.

## Minimal Lean acceptance steps

1. Prove the displayed finite kernel majorant for the exact restricted centered sum, reusing divisor/phi lemmas; no new generic framework.
2. Prove the two pool inequalities (h>0 and h=0); reuse divisor_pow_subpower, actualProductCoefficient_norm_le, ownerError_le_active_pool, modeScalar_norm_le_log_sq and conductor_log_payment. Make the near restoration estimate on the actual mode, not a new frozen F formula.
3. Apply the estimate at R=floor(sqrt(N)/log(N)^2097177), D=floor(N^(191/384)), P=17, with the existing signed consumer. The remaining mathematical obligation is the full-product signed deep estimate. Do not claim this is supplied by ordinary BV/BDH or the already paid middle band.

## Reproducible finite sanity check (not proof)

The following Python 3 code was run locally; output: PASS: 37500 exact rational kernel checks; 250 aggregate checks (including x=N).
```python
from fractions import Fraction
from math import gcd
from random import Random
Q=150
D=[[] for _ in range(Q+1)]
for e in range(1,Q+1):
 for q in range(e,Q+1,e): D[q].append(e)
phi=[0]+[sum(gcd(i,q)==1 for i in range(1,q+1)) for q in range(1,Q+1)]
mu=[0]*(Q+1); mu[1]=1
for q in range(2,Q+1): mu[q]=-sum(mu[e] for e in D[q] if e<q)
rng=Random(17); count=pool=0
for j in range(250):
 N=rng.randrange(2,300); x=N if j%5==0 else rng.randrange(1,2*N+1)
 h=abs(N-x); R=rng.randrange(0,Q+1); S=rng.randrange(0,Q+1)
 actual=Fraction(0)
 for q in range(1,Q+1):
  if gcd(N,q)==gcd(x,q)==1:
   c=lambda e: phi[e]*int(h%e==0)-1
   value=Fraction(sum(mu[f//e]*c(e) for f in D[q] if f>R for e in D[f] if e>S),phi[q])
   below=Fraction(sum(mu[f//e]*c(e) for f in D[q] if f>R for e in D[f] if S<e<=R),phi[q])
   physical=Fraction(c(q),phi[q]) if q>max(R,S) else Fraction(0)
   assert value==below+physical
  else: value=Fraction(0)
  tau=len(D[q])
  env=Fraction(tau*(sum(phi[e] for e in D[q] if h%e==0)+tau),phi[q])
  assert abs(value)<=env
  assert Fraction(q,phi[q])<=tau
  actual+=abs(value); count+=1
 if h==0: assert actual<=2*sum(len(D[q])**2 for q in range(1,Q+1))
 else:
  harmonic=sum((Fraction(1,q) for q in range(1,Q+1)),Fraction(0))
  tauh=sum(h%e==0 for e in range(1,h+1))
  maxcube=max(len(D[q])**3 for q in range(1,Q+1))
  assert actual<=maxcube*(tauh+1)*harmonic
 pool+=1
print(f'PASS: {count} exact rational kernel checks; {pool} aggregate checks (including x=N).')
```

## Evidence boundary

Slava's Compile Env, P2, P3, P4 and Cloud Compile returned MCP SSE HTTP 429. P1 read-only task job_4517c1c3cb2343ec93ec2b9295e0d593 passed; its disk has 0 available bytes and no matching P3BActualFarLowBetaDeepPhysical.olean was found. Local container has no Lean installation. No new Lean module compiled, no new axiom audit, no new finite certificate coverage, no frozen F formula closed. No deletion or interference with other lines. Mathematical derivation and finite regression are recorded separately from Lean acceptance.
