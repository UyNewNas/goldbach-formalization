# F043: actual occupied row check for the one-long physical band
Baseline 7ac78cb75f859924dda027668af72202a9f770c4. S1 b=3/4, frozen F043/F041 and S2 unchanged. Mathematical occupancy result, not new analytic payment or compiled Lean. This is the admission test requested at the end of PHYSICAL_OWNER_ONELONG_BAND_20261210.md.

## Actual occupied row outside both previous Brun predicates

Fix the original positive trim, width and 0<zeta<=1/1000 within the existing consumer assumptions, and fixed K. For integers m tending to infinity, Bertrand gives distinct primes p,r,s in (2^(12m),2^(12m+1)], (2^(32m),2^(32m+1)], (2^(56m),2^(56m+1)] respectively. Set N=2*p*r*s, t=(p*r,s), both orders zero, pair=([owner p,owner r],[unit,owner s]). Both literal order-0 role lists are [mobius,logarithm], and the dyadic lower endpoints are precisely A=2^(12m), B=2^(32m), U=2^(56m). N is even, all variables positive and below N.

As m grows, log N=(100m+O(1))*log 2. Hence the two group logarithmic exponents tend to .44,.56. Their product is exactly N/2, which is between the original lower product cutoff (of order N^(1-trim)) and N for every sufficiently large m at fixed trim>0. The order and balance inequalities are strict in the limit: .44<.56 and .44-(3/4)*.56=.02>0. Thus the original affineRegion holds and smoothPhysicalPairOuterRamp_eq_one_of_affineRegion applies to this integer tuple. The theorem is not restricted to prime coordinates; the first coordinate here is composite, as permitted by the expanded HB bank. Choose actual chart j by originalDyadicChartWeight_sum_eq_one, using the original dyadic cutoff lo/hi conditions and the existing original chart height; at least one nonzero term exists. Nonzero window gives t_i/2<2^j_i<2*t_i. The actual complete chart scale is therefore comparable to N, and chartRoughness K j=N^o(1) for fixed K, uniformly over these choices. All three primes exceed that cutoff for large m.

For group 0, p^3 < p*r (since r>p^2 eventually), so the actual Mobius cutoff p <= (2*2^j_0)^(1/3) holds. The group-1 Mobius factor is the unit and passes. In P5ActualHBDyadicOccurrenceFamily.blockCoefficient the only factor tuple with nonzero assigned weight in the first block word is (p,r): the divisors of pr are 1,p,r,pr and only p fits the Mobius block. The second block word has only (1,s). Hence blockCoefficient values are -log r and log s, exactly; no cancellation inside these two original block coefficients. By P3BActualSmoothBlockOrders.blockPairWeight the selected chart weight, order scalars and log denominators are nonzero, so blockPairWeight != 0. Owner bank membership follows the original bank and blockWords specs, not an arbitrary exponent row. The first medium block is p: log_X A -> .12, between 3*zeta and 1/3+zeta/4, and index 0 is the first occurrence. Select its complement owner for r*s (exists by owner_owns); any retained frequency, e.g. xi=0, is permitted. This gives genuine actual Row witnesses for arbitrarily large even N with original S1 parameters.

For the free log occurrence s, short endpoint product M=A*B=2^(44m), so M<=N^(.45) eventually and M>N^(.39). For the only other one/log occurrence r, its short product A*U=2^(68m)>N^(.39). Thus wideOneBrunEligible fails. For wideBrunEligible the only possible selected pair is r,s; its short endpoint A>N^(.09). The unit and both Mobius roles cannot supply an alternative. Consequently wideBrunEligible also fails. This proves the new criterion is not empty at the actual row / old global Brun predicate level.

## Separate physical support test (not paid)

The preceding proof does NOT show that any particular owner of these rows has an active physical modulus in the interval (C,floor(N^.54)] outside physicalEligibleCells, unitSlotModuli and paidModuli. In particular the old retained Full87 fallback witness >N^.5977 is outside this band; it cannot be used as evidence here. The actual cell test from P3BActualTaggedRegularSum requires physicalRegularBox AND LegalPartition, with the exact endpoint NumericGates. Therefore the previous one-long band lemma could still pay an already empty physical remainder on this witness. No claim of a nonzero discrepancy or incremental accepted coverage. Before writing an optional production band adapter, check one actual historical raw-support/label witness in the band together with these exclusions, or prove its absence. Do not generate arbitrary unrestricted moduli or count row occupancy as a terminal closure.

## Small exact finite regression (actual execution)

Ran local Python using SymPy nextprime/isprime to check four concrete examples, not a primality certificate or formal proof. The asymptotic existence proof above uses Bertrand independently. Integer inequalities are checked by exact powers, no floating-point exponent comparison.

```python
from sympy import nextprime, isprime
for m in (4,8,16,32):
    p,r,s=[int(nextprime(2**(k*m))) for k in (12,32,56)]
    N=2*p*r*s
    L=lambda n: 1<<((n-1).bit_length()-1)
    a,b,c=map(L,(p,r,s)); M=a*b
    assert M**100 <= N**45 and M**100 > N**39
    assert (a*c)**100 > N**39
    assert a**100 > N**9
    assert (p*r)**4 > s**3 and p*r < s
    assert p**3 < p*r
    assert all(isprime(v) for v in (p,r,s))
    assert [d for d in (1,p,r,p*r)
            if a<d<=2*a and b<(p*r)//d<=2*b]==[p]
    print(m,N.bit_length(),a.bit_length()-1,b.bit_length()-1,c.bit_length()-1,'PASS')
```
Actual output:
```
4 402 48 128 224 PASS
8 802 96 256 448 PASS
16 1602 192 512 896 PASS
32 3202 384 1024 1792 PASS
```
The check does not evaluate the full chart/rough cut numerically and does not evaluate the actual physical sieve policy.

## Terminal delta and stop rule

Actual S1 root b=3/4 -> F043 -> hUpper. Existing accepted suppliers retained: original row bank, chart geometry, one-long Brun, small/middle/low-beta projection and signed deep split. Previous mathematical physical restoration and below-conductor transfer remain uncompiled. One new actual occupied non-Brun row family established mathematically, physical support novelty still UNKNOWN. F041 actual spectral applicability, actual physical signed estimate and matching density still OPEN. New Lean accepted nodes 0, new certified finite coverage 0, F closure 0, S1 closure 0. No new source helpers, changes to assumptions, policy, target or caches. P1 session terminated, P2 and Slava SSE HTTP 429; no new compiler or axiom audit. Main skill read; supporting reference attachments previously inaccessible. Given repeated unaccepted rounds, stop optional band-adapter work until actual physical support novelty established; prioritize necessary existing consumer bridges and the genuine high-physical estimate. No repeat of numerical tests or blanket build. Cost of required analytic proof remains unknown.
