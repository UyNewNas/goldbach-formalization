# F043 — exact classical boundary and odd raw band payment

Baseline 9d2ce3568a83f1913fb9ebc59ee46c1e7e4a1ff7. S1 b=3/4, original F041/F043/S2 unchanged. No new external theorem, no accepted Lean declaration, no new formula closure. Previous accepted raw even slice remains valid.

## 1. Twisted correlation: stop signal
Rechecked manuscript repository UyNewNas/chen-imbalanced-semiprimes, master, proof-library/source/distribution-medium-completion-20261010.txt, section 10, item (iii): Fourier/Poisson summation and complete Kloosterman Weil. Also distribution-prime-product-completion-20261010.txt explicitly uses |S(bj,k;q)|<=tau(q)*sqrt(q)*gcd(j,k,q)^(1/2). Existing formalization ImbalancedChen/Part3CompletedReciprocalWeil.lean calls completeKloosterman_weil q m a. No general rational-function Weil supplier identified in this finite manuscript boundary. MathlibNt dependency source not present in inspected GitHub tree. Do not infer general rational bound from ordinary Kloosterman or introduce it as a premise. Nonzero k in c/(x+h)-c/x+kx adds third simple pole at infinity (after t=x/(x+h), at t=1), whereas zero twist reduces to ordinary Kloosterman. This does not prove logical non-derivability from approved inputs; it rules out the claimed direct substitution. General Weil is a known classical candidate, not admitted in this formalization scope.

Alternative using ONLY complete periods of q2 in one-step q-vdC does not yield the needed improvement for the .12 occupied witness: with q=N^(theta+o(1)), q1=N^(alpha+o(1)), q2=N^(beta+o(1)), H=N^(x+o(1)), beta<=x and alpha+beta=theta, the shift diagonal bound sqrt(H*q1) has exponent (x+alpha)/2>=theta/2. At theta=.5978 this floor is .2989; required pointwise exponent <1-.12-.5978=.2822. Applies to both .32 and .56 slots; arbitrary short overlap remainders would also need payment. This is a limitation of that sufficient budget, not a lower bound for the arithmetic sum. Keep .9783 conditional budget from previous note unaccepted; stop this particular route until a valid original supplier or independent derivation is found.

## 2. Actual unpaid odd raw slice (same original band)
Existing accepted P3BActualRawBand5978.eventually_modeHighRawBandSlice_logAccuracy has Even xs.length and rank>=3. The numerical ceiling proof in P3BActualTaggedRemainderCeiling uses evenness only to obtain support, primeFactorsList length and rho=1. Raw retention directly implies q=xs.prod in universe; q in physical support by (1,q), since 1 divides nonzero small-prime product. Prime factors list length is xs.length by primality. Outer_of_raw and coefficient definition give coefficient(q)=moebius(q)=(-1)^xs.length, nonzero for squarefree raw q. Thus highCells membership is parity-neutral, and the same unchanged two-low-rank/physical-size exclusions, NumericGates ceiling, and original raw_modulus_le_legal_partition establish all owner masks. No need to prove attached rho=-1 for the upper estimate: use original rho_abs_le_one; zero attached weights are harmless. Candidate 02cf7cddc11faa884899f1ae461309a25319db13, blob 95dbd10bdd0ade75fb8c52cf64489a8f7855df2d, RawBandAnyParityCeilingCandidate.lean (133 lines), uses private original ceiling and rank sign suppliers and changes only the raw witness entry. Not compiled; do not promote.

For any finite Q of literal raw moduli in N^.5977<q<=floor(N^.5978), D<q, rank>=3, on actual band5978Eligible rows, rerun the accepted finite reindexing of P3BActualRawBand5978 using above parity-neutral geometry. Replace hFacts rho=1 with coefficient(q)!=0 (needed for coefficient_eq_rank_sign) and use rho_abs_le_one at final hBand. Same unique a=1 argument, all owner exclusions, exact label fibres, full discrepancy at R=0, and Row.mode_error_eq_sum_medium_discrepancies. SignedSmall remains exactly actual rho; arbitrary signs retained. Existing accepted occupied two-long theorem has arbitrary complex rho with norm<=1. Consequently the joint even+odd raw slice has the SAME bound N/log^A, not twice that bound, at mathematical source level. This is a direct application of previous accepted suppliers plus the parity-neutral geometry, not a newly accepted Lean payment. Literal complement split still awaiting compilation.

Actual new subfamily: on the .101 short-exponent occupied row from ACTUAL_DENSE_TWO_LONG_BAND_OCCUPANCY, choose 32767 of the fixed 32768 disjoint exponent intervals of that note. All original prefix tests remain valid for the smaller word: the same max^(32768+2) cap, shared mesh cell, first stop and later inherited action conditions apply. The same keeps_cluster_prefix argument applies to the odd word; raw retention via mem_firstExitRetainedModuli_iff_validSelection. The exact bounds r=32768, lo=.5977/(r-3), hi=.5978/(r+2) imply (r-1)*lo>.5977 and (r-1)*hi<.5978. Thus every product in this fixed 32767 interval family is in the literal high band, coprime to N=2prv, and excluded from the previously paid even slice by parity. Positive liminf harmonic mass follows from the same fixed-interval prime harmonic estimate; unique factorization. At small factor 1, lower Rosser weight is 1 when L>1 (empty prime list, product 1<L and vacuous prefix tests), so attached rho=-1 mathematically. Exact named provider lowerWeight_one not verified in inspected source; do not claim compiled sign proof or active odd witness Lean acceptance. The new bound itself needs only |rho|<=1 and not that normalization. Nonzero elementary summand at x=N/2 under the earlier actual row construction if lowerWeight_one is bound; no claim of nonzero sum. The .12 short exponent witness of previous turn remains outside band5978Eligible, including both parities, and is NOT paid by this extension.

## 3. Executed local exact regression
Python fractions, seed 4317. Output:
32768 strict margins 17931/327650000 2989/81925000
32767 strict margins 5977/163825000 8967/163850000
synthetic signed partition 200 PASS
slot 8/25 q1 min 1389/5000 completion floor 2989/10000
slot 14/25 q1 min 189/5000 completion floor 2989/10000

Script:
```python
from fractions import Fraction as F
from math import gcd
from random import Random
r=32768;lo=F(5977,10000)/(r-3);hi=F(5978,10000)/(r+2)
for k in (r,r-1):
 assert k*lo>F(5977,10000) and k*hi<F(5978,10000)
 print(k,'strict margins',k*lo-F(5977,10000),F(5978,10000)-k*hi)
rng=Random(4317);checks=0
for _ in range(200):
 N=2*rng.randrange(20,80);Q={q for q in range(2,35) if gcd(q,N)==1};ranks={q:rng.randrange(3,9) for q in Q};odd={q for q in Q if ranks[q]%2};even=Q-odd
 def err(T):
  return sum(((-1)**ranks[q])*F(rngweights[x])*(int((x-N)%q==0)-F(int(gcd(x,q)==1),sum(gcd(i,q)==1 for i in range(1,q+1)))) for q in T for x in range(1,N+1))
 rngweights=[rng.randrange(-3,4) for x in range(N+1)]
 assert err(Q)==err(odd)+err(even);checks+=1
print('synthetic signed partition',checks,'PASS')
for x in (F(32,100),F(56,100)):
 theta=F(5978,10000);amin=theta-x
 assert (x+amin)/2==theta/2
 print('slot',x,'q1 min',amin,'completion floor',theta/2)
```
Synthetic partition tests check signs and exact kernel identity, not Full87 execution or asymptotic bounds. Prior zero-twist 2900-case modular identity independently rerun PASS. No Lean build submitted because import-only diagnostic previously timed out, no current proof acceptance; no new external inputs. Supporting plugin reference files not independently reread. Next necessary step only verify parity-neutral ceiling when compiler is available, then reuse actual band proof replacing even rho=1 with coefficient!=0 and norm<=1; don't expand beyond original raw band. F041/F043 OPEN; A/C/G19 untouched.
