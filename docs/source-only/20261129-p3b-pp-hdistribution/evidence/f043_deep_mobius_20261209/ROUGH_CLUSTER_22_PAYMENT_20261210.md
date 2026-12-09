# F043 — rough occurrence moments pay a broader clustered fallback slice (22 primes)

Baseline e2d51fc4ea9248c9f32be02da728a4e381b898c5. S1 b=3/4, frozen F041/F043 and original S2 unchanged. Mathematical proof on paper, not Lean verification. Same direct full-beta projection consumer, original physical signed weights, owner/cell/tag masks, cutoff C=max(D,R), cap Q=floor(N^(3/5)) and width/delta quantifier order. No change to physical policy or input contract. This supersedes the *estimate for the clustered slice* in CLUSTERED_FALLBACK_PAYMENT_20261210.md, not the original theorem or accepted sources.

## 1. Restore the original roughness in the moment bound
Let L=log N, l=log log N. Fix width and original geometry as in the log-half consumer. For an actual Row s and owner d, previous exact occurrence expansion gives |A_d(x)|<=d_12(x). In fact it gives
    |A_d(x)| <= 1_{P^-(x)>z_s} d_12(x),  x>=1,
with P^-(1)=infinity and z_s=chartRoughness K s.j.
This follows from actual_eq_base_mask, roughOne_mul and rough_tuple_weight_mask in the literal P5ActualRoughHeathBrownWords, and Row.selected_gate/Row.ownerAtom_beta_eq/Row.mediumMass_eq_divisorSum plus normalized_split and mellinTwist_mul in P3BActualMediumAtomSum: every nonzero positive tuple consists of rough factors at the same original cutoff. Owner and selected-carrier conditions only delete tuples. The proof does not remove roughness from beta, replace beta by independent unrestricted coefficients, or assume the product difference x-N is rough.

By actual occupied chart geometry (P3BActualSmoothRoughCutoff, P3BActualSmoothCarrierWidening, original coef:complete-scales and eventually_actual_medium_owner_local_window used by exists_actual_medium_family_nonmodulus_licences), the argument v=2^(6K+2)*chartXplus s.j of the rough cutoff obeys c N^c0 <= v <= C0 N for a fixed c0>0. Indeed the occupied chart has complete product >= N^(1-trim-width) up to fixed constants, and comparable chart endpoints. Alternatively use the source local window d.scale<=v and moving-residue N<=d.scale^(1+kap), plus the occupied chart upper bound. Thus uniformly in actual s,
    log z_s = log(v)/(log log(v))^3 >= c1 L/l^3
eventually. The original positive carrier is in [1,Y], Y=ceil(8192 exp(width) N). Fixed constants are chosen before all N,s,owners.

Let H= sum_{n<=Y, P^-(n)>z_s} 1/n. By the finite Euler-product majorant
    H <= product_{z_s<p<=Y}(1-1/p)^(-1) <= O(l^B)
for a fixed B. To see the last inequality without importing a new analytic theorem, the original prime SW specialization at modulus 1 gives pi(t)<<t/log t (an elementary Chebyshev bound suffices). Partial summation on z_s<p<=Y gives sum 1/p << 1/log Y + log(log Y/log z_s) = O(1+log l); the higher terms in log(1-1/p)^(-1) have bounded sum. Exponentiate. No quantitative Mertens constant is required. If z_s>=Y the assertion is immediate. Then for any fixed positive integer k, ordered factorization of rough n and summing the last variable trivially give
    sum_{n<=Y, P^-(n)>z_s} d_k(n) <= Y H^(k-1).
Using d_h d_j<=d_hj from the previous proof, for every fixed integer p>=1,
    sum_{x<=Y}|A_d(x)|^p <= Y H^(12^p-1) << N l^B_p.
This is a qualitative asymptotic saving relative to a fixed power of L. B_p is huge but FIXED, and uniform in all actual rows; no computation of the high-order divisor table, no claim of a useful explicit finite N threshold.

## 2. Enlarge the exact modulus slice

Fix a>0 and B>=0 (for the old witness take a=1/60000; any fixed a>0 is allowed). For sufficiently large N define S22 to be the positive moduli q<=Q containing 22 distinct primes >=N^a whose largest/smallest ratio is at most 2^32768 * L^B. The fixed factor ensures inclusion of the previous fixed-ratio witness class. Additional factors are allowed. Use intersection with the exact original support and all existing masks only; no change to rho. This includes every q in the previous S_N for the same a. The original q cutoff C is applied unchanged.

If the least cluster prime lies in [2^j,2^(j+1)], all cluster primes lie in O(1+log L) dyadic intervals above N^a/2 (up to a fixed factor). The reciprocal prime mass is O(l/L) by the same prime bound. There are O(L) j. For the set of distinct squarefree products b of these 22 primes, b<=Q,
    sum_b 1/b << L*(l/L)^22 = L^(-21) l^22.
Overcount multiples q=b*k with k<=Q/b:
    sum_{q in S22} 1/q << L^(-20) l^22;
    sum_{q in S22} 1/phi(q) << L^(-19) l^22.
The second follows phi(b*k)>=phi(b)phi(k), 1/phi(b)<=2^22/b and the elementary harmonic tau majorant. For the mean this last coarse bound alone has no reserve at P+2=19. Improve it directly, using q<=Q: for all q>=1,
    q/phi(q)= product_{p|q}(1-1/p)^(-1) << l^B0.
Indeed primes p<=L give O(l^B0) by the same Chebyshev partial summation; primes p>L contribute bounded log product because their number <= log Q/log L and 1/p<1/L. Thus
    sum_{q in S22} 1/phi(q) << L^(-20) l^(22+B0).
Keep this improved mean estimate; using only the previous tau^11 mean would be insufficient. From section 1 at p=1, sum_x |A_d(x)| << N l^B1, so the full exact coprime mean on S22 is O(N L^-20 l^B2)=O(N/L^19).

## 3. Nonzero complete differences: fixed Hölder interpolation

Let B(x)=# {q in S22: q divides |x-N|}, for 1<=x<=Y, x!=N. By nonzero multiple counting, and B(x)<=tau(|x-N|),
    sum B(x) << N L^-20 l^22,
    sum B(x)^2 << N L^3.
The latter is the elementary tau^2<=d_4 bound; shifted |x-N| has multiplicity at most two and upper endpoint max(Y,N). No assertion of roughness of |x-N|. Set p=64, t=p/(p-1)=64/63. Interpolation between first and second moments (ordinary Holder applied to B^(2-t) B^(2(t-1))) yields
    sum B(x)^t <= (sum B)^(2-t) * (sum B^2)^(t-1).
Then Holder with exponents p,t and section 1 gives
    sum |A_d(x)| B(x)
       <= (sum |A_d|^p)^(1/p) (sum B^t)^(1/t)
       << N L^[(-20)(p-2)/p + 3/p] l^B3
       = N L^(-1237/64) l^B3.
The fixed reserve beyond owner accuracy 19 is 21/64. Since l^B3=o(L^(21/64)), this is O(N/L^19). For x=N use exactly the prior bound N^.6*d_12(N)=O(N^.7), and pay it separately. All coprimality masks are retained in the exact discrepancy and only dropped in the absolute majorant; the entire original centered full projection is bounded as in the prior proof.
    sum_{q in S22}|highDiscrepancy 0 N d q| << N/L^19.
Aggregate the exact slice via ownerError_le_active_pool with F(q)=1_{q>C,q in S22} highDiscrepancy 0 N d q, modeScalar<=36L^2 and ownerBank_card<=13. Obtain the original signed slice O(N/L^17), at every actual row uniformly. No new hypotheses or changes to the original hTail.

This is a stronger mathematical estimate than the previous fixed-ratio 32768-prime slice. It can use the milder p=8/r=28 option for much lower fixed moment order if that makes a future necessary implementation cheaper. Do not build a large table for d_(12^64).

## 4. Actual strict enlargement under the original Full87 witness assumptions

This is more than a formal enlargement of the set predicate. In the proof of P3BHistoricalThirdFallbackWitness.historical_word_outside_medium, the interval constructor supplies t<U strictly inside one original mesh interval, with .5977/r<t<U<.5978/(r+2), r=32768. Choose t<t1<t2<U. At arbitrarily large N=2^D choose r-1 distinct primes in consecutive dyadic intervals starting at 2^ceil(t1 D), via Bertrand; choose one further prime in (2^ceil(t2 D),2^(ceil(t2 D)+1)]. For large D every exponent lies in (t,U), and the last prime is larger than the first group by a fixed positive power of N. The list is sorted decreasing. All primes exceed N^a at a=1/60000, and are below N^(19/96). All prefix tests in the existing witness proof depend only on the lower/upper prime exponent bounds and common mesh cell (hAdm, hs1, hs2, hs3, hs8, hOld); these remain true: q>N^.5977, and (max p)^(r+2)<N^.5978<=N^HistoricalThirdCoarse.initial e. Thus the exact keeps_cluster_prefix argument of P3BOriginalFull87FallbackWitness still gives raw retention, and rho_one_of_even_raw_word gives rho=1 with small factor one. The existing owner-complement lemma applies, where an actual owner is occupied. The product has precisely r prime divisors, so cannot satisfy the old requirement of r primes in a single ratio <=2^r. It has at least 22 primes in the first group within that fixed ratio, so satisfies S22 even for B=0. This provides a new actual coefficient-support subfamily outside the old paid slice, not an assertion that its discrepancy is nonzero. The proof of the enlarged witness is source-level reuse, uncompiled; its original parameter hypotheses are preserved.

A broad exponent cell need not contain even two primes within a fixed polylogarithmic ratio. Fixed rank, even very large, does not by itself guarantee this clustering as N grows. Do not claim arbitrary high-rank words are covered or that the Full87 global cover obstruction is gone. No estimate of the remaining signed complement or of its actual sign is proved.

## 5. Actual finite arithmetic check and next necessary node

Local Python Fraction calculation executed exit 0 (no numerical certificate or Lean check):
```python
from fractions import Fraction as F
p=64; r=22; t=F(p,p-1)
e=((2-r)*(2-t)+3*(t-1))/t
assert e==F(-1237,64) and e<-19
print(p,r,e,-19-e)
```
Values: 64,22,-1237/64,21/64. Exact alternative pairs (p,r,e) from the same run: (4,42,-77/4), (8,28,-153/8), (16,24,-305/16), (32,23,-627/32), (64,22,-1237/64). No repeat of prior finite divisor tests.

Minimum unpaid proof work if compiling: reuse the original rough tuple mask, fixed-order divisor majorant and original source prime bound; prove the uniform rough harmonic moment once, then direct slice estimate and actual consumer partition. Do not build separate d_(12^64) numerical or generic high-rank infrastructure. No new Lean source candidate created because compilation is blocked and earlier source candidates remain unaccepted. Slava SSE HTTP 429, P1 session terminated. Skill main read; reference reuse-first-cost-calibration.md unavailable (resource not found). No change to accepted objects, G19, Full87 cache, original density, F041 same-family input or fixed F formula. Terminal delta: stronger mathematical slice 1, strict mathematical actual support enlargement 1 (same witness assumptions), new Lean accepted nodes 0, new certified numerical coverage 0, F closures 0, S1 closures 0. Remaining original nonclustered signed physical remainder OPEN. Stop further tuning r/p unless it removes a real residual family; prioritize actual nonclustered cancellation or required direct projection/consumer acceptance.
