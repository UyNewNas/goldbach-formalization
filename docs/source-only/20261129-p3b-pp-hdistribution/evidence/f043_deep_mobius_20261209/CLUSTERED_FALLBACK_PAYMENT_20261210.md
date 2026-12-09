# F043: sparse clustered Full87 fallback moduli are paid on the original full physical remainder

Baseline 92c85c21dc601ac2ffee383c3749ed68aef7b77f. Active S1 b=3/4; frozen F041/F043 and S2 unchanged. This is a new mathematical estimate on an actual subfamily of physical moduli, NOT Lean acceptance or a full F043 proof. Preserve the original coefficient, owner, tag, cap, cut and quantifier order. No policy adjustment. The direct full projection route in DIRECT_FULL_PROJECTION_20261210.md is the consumer; do not require the older deep candidate chain.

## 1. Actual subfamily and source identity

Let r=32768 and a=1/60000, fixed exactly as motivated by the existing actual witness. For N sufficiently large let S_N consist of positive physical moduli q<=floor(N^(3/5)) that have r distinct prime divisors all >=N^a, all in one interval [2^j,2^(j+r)] for some nonnegative integer j. Additional prime factors are allowed. Intersect with the unchanged actual active support and all original owner/cell/cut masks in the existing modeHighRemainderAbove 0 C, C=max(D,R). The cluster predicate is only an exact partition of that sum. It does not change rho or the mean.

This is not merely hypothetical index occupancy: in P3BHistoricalThirdFallbackWitness.historical_word_outside_medium the proof constructs xs=(List.ofFn p).reverse via dyadic_primes rank j D, explicitly proves 2^j<=p<=X=2^(j+rank) for every member (hb), and 2^j>=N^t with t>upperExponent/rank>1/60000, at N=2^D. The same construction enters P3BOriginalFull87FallbackWitness.actual_full87_outside_medium, with original rho=1 and q>N^.5977, outside Medium support. Its public statement does not expose j/t; the proof does. Its original prefix/chronology and fixed small-buffer hypotheses are unchanged. P3BActualTaggedRemainderCeiling.eventually_large_raw_word_in_owner_complement gives complement membership for each occupied owner under its original assumptions. No claim about a nonzero discrepancy for a particular owner. For applying this subfamily bound use the original hCap; the witness product itself also has upper exponent below .5978 by hCubes in its construction. Thus this is a genuine payment of a family containing the known clustered modulus witness, not a proof that every uncovered modulus has this shape.

## 2. Harmonic sparsity on exactly this family

Write L=log N. For every eligible cluster interval, the sum of reciprocal primes in it above N^a is O_{r,a}(1/L). This follows by dividing into at most r+1 dyadic intervals and the elementary prime upper bound pi(y)=O(y/log y), which also follows from the original prime Siegel-Walfisz input at modulus 1 (coefficient-appendix.tex, coef:small-aux-SW and its prime specialization). Each relevant dyadic lower endpoint is >=N^a/2^(r+1), so its log is >=aL/2 eventually. There are O(log N) possible j since p<=q<=Q. Denote by B_N the distinct squarefree products of r such primes. Overcount by ordered r-tuples and then by j:
    sum_{b in B_N} 1/b << L^(1-r).
Only b<=Q are relevant. For every q in S_N, q=b*k for at least one such b; overcount by all k<=Q/b. Thus
    sum_{q in S_N} 1/q << L^(2-r),
    sum_{q in S_N} 1/phi(q) << L^(3-r).
For the second, phi(b*k)>=phi(b)phi(k), 1/phi(b)<=2^r/b, and sum_{k<=Q}1/phi(k)<=sum tau(k)/k<=(1+log Q)^2 (already used in original divisor mean estimates). No lower bound for actual rho, no replacement of tag or coprimality mask. Constants can be very large but are fixed before N.

## 3. Sharper moment using the literal HB occurrences

Use actual Row.selected_gate, Row.ownerAtom_beta_eq, Row.mediumMass_eq_divisorSum, attachMediumOwner_beta_eq_mixed_sum, norm_normalizedOccurrenceFactor_le_one, mellinTwist_mul, and Row.left_length/right_length. At most six normalized original factors per group, at most twelve total. Their coefficient norms are <=1, the Mellin phases have norm 1 at positive integers, and the selected carrier and owner restriction only delete tuples. Therefore the actual product coefficient A_d(x)=actualProductCoefficient d x has
    |A_d(x)| <= d_12(x)   (x>=1),
where d_k counts ordered factorizations into k positive factors, padding missing slots by 1. This is stronger than the generic tau(x)^12 bound. It does not rely on cancellation between owners or on bounded beta alone. The exact product carrier lies in [1,Y], Y=ceil(8192*exp(width)*N), by the same actual family scale/carrier licences used in P3BActualFarBetaMode. All constants uniform in actual Row and owner at fixed width. The chosen occurrence is counted once, not twice.

For positive integers h,j, d_h(n)d_j(n)<=d_{hj}(n): on a prime power n=p^v the two weak compositions of v are margins of a nonnegative h-by-j integer matrix. Choose a deterministic greedy margin-filling matrix. The margins recover both inputs, giving an injection into weak compositions with hj parts. Multiply over primes. Thus d_12^4<=d_20736 and tau^2=d_2^2<=d_4. The original elementary divisor counting bound sum_{n<=Y}d_k(n)<=Y(1+log Y)^(k-1) follows by summing all but the last of the k factors (same elementary method as frozen coef:mixed-moment). No external shifted-divisor estimate is needed. In particular, by Cauchy and the multiplicity at most two of |x-N| for x!=N,
    sum_{1<=x<=Y, x!=N} d_12(x)^2 tau(|x-N|)
      <= (sum_{x<=Y}d_20736(x))^(1/2)
         (2 sum_{h<=max(N,Y)}d_4(h))^(1/2)
      << N L^10369.
The exponent is exactly (20735+3)/2=10369. Removing x=N before applying the divisor function is essential.

## 4. Pay the full original centered discrepancy on S_N

At conductor cutoff zero, highDiscrepancy is the nonprincipal character sum; for positive q and N coprime q it is the exact original congruence minus coprime mean, and is zero otherwise. This uses the already present discrepancy_eq_nonprincipal_characters and highDiscrepancy_eq_productKernel. In taking an upper bound only, drop the physical coprime masks, using absolute values:
    |highDiscrepancy 0 N d q|
      <= sum_{x<=Y, x=N mod q}|A_d(x)| + (1/phi(q))*sum_{x<=Y}|A_d(x)|.
For exact x=N pay at most |S_N|*d_12(N) <= N^.6*d_12(N) = O(N^.7) using the original divisor subpower bound (d_12<=tau^11). For the mean use section 2 and sum d_12(x)<<N L^11: O(N L^(14-r)).

For the nonexact congruence let B(x)=# {q in S_N:q divides |x-N|}; B(x)<=tau(|x-N|). Because the zero difference is excluded, counting nonzero multiples gives
    sum_{1<=x<=Y,x!=N} B(x) <= 2 max(N,Y) sum_{q in S_N}1/q
      << N L^(2-r).
Weighted Cauchy before any pointwise subpower loss yields
    sum_{x!=N} |A_d(x)| B(x)
      <= (sum_{x!=N}d_12(x)^2 B(x))^(1/2) (sum_{x!=N}B(x))^(1/2)
      << N L^((10371-r)/2).
With r=32768 the exponent is -22397/2=-11198.5. Adding all three terms and using existing power-versus-log payment gives a uniform owner pool O(N/L^19), in fact far more saving. With ownerError_le_active_pool applied to F(q)=indicator(q>C and q in S_N)*highDiscrepancy 0 N d q, ownerBank_card<=13 and modeScalar_norm_le_log_sq<=36 L^2, the exact original signed S_N portion is O(N/L^17). The mode sum outside S_N is the new residual; the original signed weights and masks are unchanged in both summands. The stronger exponent before exact-term absorption is -11196.5 at mode level; report only the needed 17. The argument holds for every actual Row, not just an occupied non-Brun witness.

No assertion that the complement is empty or that every fallback word is clustered. In particular fixed *logarithmic exponent cells* may have prime ratios N^epsilon, not fixed multiplicative ratio, and cannot use the O(1/L) prime reciprocal interval bound; do not extrapolate from the witness. Also this is not a proof of NumericGates for the witness. It bypasses those gates for this precise sparse slice and retains the original policy. F041 same-family classical applicability and matching density still OPEN.

## 5. Small finite regression, executed locally (not Lean evidence)

```python
from math import comb
from fractions import Fraction
from sympy import factorint
from random import Random
r=Random(4314)
def d(k,n):
    z=1
    for e in factorint(n).values(): z*=comb(e+k-1,e)
    return z
for n in range(1,3001):
    assert d(12,n)**4<=d(20736,n)
    assert d(12,n)**2<=d(144,n)
    assert d(2,n)**2<=d(4,n)
for _ in range(100):
    N=r.randrange(10,150);Y=2*N
    S=set(r.sample(range(2,N),min(15,N-2)))
    B={x:sum((x-N)%q==0 for q in S) for x in range(1,Y+1) if x!=N}
    assert sum(B.values())<=2*Y*sum(Fraction(1,q) for q in S)
    lhs=sum(d(12,x)*b for x,b in B.items())
    assert lhs**2<=sum(d(12,x)**2*d(2,abs(x-N)) for x in B)*sum(B.values())
    assert all(b<=d(2,abs(x-N)) for x,b in B.items())
print('PASS: 3000 divisor-moment triples, 100 sparse congruence-pool checks')
```
Actual exit 0, exact output as above. Finite checks test only the combinatorial/weighted moment inequalities, not the prime asymptotic, actual Full87 policy or Lean theorem.

## 6. Smallest remaining implementation / terminal delta

Reuse original normalized occurrences and existing fouvryTau ordered-product counting, do not construct a general sparse-sieve library. Necessary nodes: actual d_12 majorant (including owner mask), one fixed-order moment comparison, reciprocal mass of actual cluster slice, direct owner-pool estimate and exact partition of original full mode. Only compile these if existing environments recover; no new unverified helpers this turn. P1 session terminated; Slava/P2/P3 SSE HTTP 429. Main skill read; supporting references previously inaccessible. Existing accepted results untouched. New mathematical estimate on actual clustered subfamily 1; new Lean accepted nodes 0; new certified finite coverage 0; complete F closure 0; S1 root closure 0. The remaining complement (including broad nonclustered high-level words) needs genuine signed cancellation. No expanding the proof scope, no new external hypothesis, no G19/Full87 rebuild. Mathematical proof status is separate from source/Lean acceptance. The new sparse slice is not a solution of the global obstruction.
