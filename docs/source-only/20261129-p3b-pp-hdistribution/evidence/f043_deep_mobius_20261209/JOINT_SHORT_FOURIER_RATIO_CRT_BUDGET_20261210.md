# F043 — joint short-variable/Fourier-ratio CRT completion: improved budget, still insufficient

Baseline e95fbe0f2f4fea760be5bbfe718c947074693667. S1 b=3/4; original F041/F043 and S2 unchanged. This is a source-level mathematical derivation and a stopping signal for this sufficient route, not a paid .12 row or Lean acceptance. It uses only original Fourier/ordinary Kloosterman Weil, no twisted rational-function input. Full Brun gap payment of DIRECT_FULL_BRUN_GAP_PAYMENT_20261210.md is retained, not counted again.

## 1. Exact local consumer and scope

Same actual .12 occupied row and fixed 32768-prime dense even raw subfamily from REMAINING_DENSE_RAW_QVDC_REDUCTION_20261210.md, not all residual moduli or rows. Short selected slot m with exponent .12, other free slots n,v with .32,.56 and unit slot. Read P3BActualMediumAtomSum.lean blob 4768e62e8e0cd4d01469285078afa2823f1145fb: Row.selected_gate, Row.ownerAtom_beta_eq, Row.mediumMass_eq_divisorSum, Row.full_product_eq_selected_complement. Read P3BActualMediumComplement.lean blob 16ee4a5c8abeaffd702c68da834cc9bfa44d8be7: attachMediumOwner_beta_eq_mixed_sum. In this slot pattern the complementary owner depends on n*v (unit slot 1), not m. Thus the existing owner-preserving retained rectangles in OWNER_TWO_LONG_BAND_PAYMENT_20261210.md are COMMON to the short m summation. Do not assume this for arbitrary rows. Same original short normalized a(m), |a(m)|<=1, m in (M,2M], M=N^(.12+o(1)), including actual Mobius and Mellin phases. Free upper polynomial expansion by the original Brun divisors in n,v and Abel prefixes in v leaves ordinary quotient intervals I,J, lengths <=X,Y with X<=N^(.32+o(1)), Y<=N^(.56+o(1)); use original endpoint scales X,Y as bounds even for short quotient prefixes. The fixed Brun divisor multipliers can be absorbed into unit b modulo q; if any multiplier is nonunit both exact primitive terms vanish. n weight f(n) has norm<=1 after the quotient change. Owner mask and original moduli are unchanged. Brun divisor count/variation and rectangles cost N^o(1), as before; gap already paid separately.

For each q in this subfamily expand only v in its additive Fourier series. For m,n units the discrepancy has exact form
 E_q = sum_{k mod q,k!=0} d(k) sum_{m,n units} a(m) f(n) e_q(k b/(mn))
       + (sum_{m,n units} a(m) f(n)) (|J|/q - C_J/phi(q)).
Here d(k)=q^-1 sum_{v in J}e_q(-kv), C_J counts units in J. Nonunit m,n give zero. The zero-frequency correction is O(M X tau(q)/phi(q)) by elementary inclusion-exclusion and is paid after modulus sum by the original reciprocal-totient bound. This keeps the exact primitive mean, not an independent mean replacement. Same interval Fourier bound as P3BSharpTwoLongCompletion.norm_sharpCoeff_le gives |d(k)| <= min(Y/q,1/min(k,q-k)). Use signed representatives, separate sign and dyadic |k| in [K,2K) (O(log q) blocks). Put K0=q/Y. For every block |d(k)|<=w=min(1/K0,1/K). All estimates below are for the original coefficients with absolute values only in Cauchy majorants; this is not an assumption of random phases.

## 2. Combine the short variable with the frequency BEFORE Cauchy

Let q=q1*q2, coprime factors, q1<M, X<q2. For one frequency block form the actual complex coefficients
 A(t)=sum_{m,k : k*m^(-1)=t mod q} a(m)d(k),
 B(t)=sum_{same pairs} |a(m)d(k)|.
Then |A(t)|<=B(t). Group t by residue u mod q1. For unit n, the q1 phase e_q1(unit*b*u/n) is common in each group. Cauchy over n and groups (drop n's q1-unit mask only in the resulting nonnegative square) gives
 |S_block|^2 <= q1*X * sum_u sum_{n in I,(n,q2)=1}
        |sum_{t mod q:t=u mod q1} A(t)e_q2(unit*b*t/n)|^2.
Here f(n) was bounded by 1, not replaced in the original signed linear sum. CRT scalings are units. Expand the square and distinguish t=t' mod q, rather than k=k' or m=m'. For off-diagonal same-group pairs, the incomplete reciprocal sum in n has SINGLE inverse coefficient proportional to t-t'. By ordinary Weil plus sharp interval Fourier completion (P3BSharpTwoLongCompletion.norm_sharpCoeff_le, Part3CompletedReciprocalWeil.norm_completeKloosterman_le_divisor_weight and completeKloosterman_zero_left_norm_le_gcd), its absolute bound is
 N^o(1)*sqrt(q2) + (X/q2)*gcd(q2,t-t').
Indeed nonzero completion frequencies are bounded by sqrt(q2) times divisor weights on those frequencies, independent of reciprocal coefficient; the harmonic sum pays those divisor weights. The zero frequency is the Ramanujan term bounded by gcd. This is ordinary one-inverse completion, NOT the shifted two-inverse twisted sum.

## 3. True ratio collision energy

Write D=sum_t B(t)^2. If K<q/(8M), same t modulo q implies the exact integer equality k*m'=k'*m (cross-product difference <q; fixed sign block). The number of equal-ratio ordered pairs is O(M K log(2 min(M,K))): write the same reduced positive ratio as p/d, and the two pairs as (a p,a d),(b p,b d); for fixed a,b the number of p,d is <=4 M K/max(a,b)^2, and sum over a,b<=2 min(M,K) is O(log(2 min(M,K))). The restriction to primitive p,d may be dropped only for this nonnegative count. Consequently D<<w^2 M K log N <= N^o(1) M/K0. For K>=q/(8M), for fixed m,m',k there are O(1) solutions k' in the block because m is a q-unit and block length <=q. Thus D<<w^2 M^2 K <= O(M^3/q) <= O(M/K0), since M^2<=Y at these scales. This gives the same bound for EVERY signed dyadic block, not only the short significant frequencies.

For G=sum_{t=t' mod q1} B(t)B(t') (includes collisions), fix k,k'. A necessary condition is gcd(k,q1)=gcd(k',q1)=g; for each m, m' is restricted to one residue modulo q1/g. Number of m' in (M,2M] is <=M*g/q1+1<=2M*g/q1 since q1<M. The sum of w(k) over multiples of g in a block is <=O(log q)/g, using 1/|k|. Therefore G<<M^2/q1 * tau(q1) log^2 q. No assumption that k is a q1-unit; the gcd weighting is essential. These two estimates separately pay the Cauchy diagonal X*D and the nonzero completion part sqrt(q2) G. In particular
 |S_block|^2 <= N^o(1) [ q1 X^2 M/K0 + X M^2 sqrt(q2) ] + the Ramanujan off-diagonal contribution.

## 4. Retain and pay the off-diagonal Ramanujan contribution at the SAME budget

Let Z=sum over t=t' mod q1, t!=t' mod q of B(t)B(t') gcd(q2,t-t'). It is an upper majorant for the zero completion mode, and the outer Cauchy factor times X/q2 contributes q1 X^2 Z/q2.

For K<=M*K0 use the actual cross difference Delta=k*m'-k'*m. It is nonzero (if zero then t=t'), divisible by q1, with |Delta|<=8KM, and gcd(q2,t-t')=gcd(q2,Delta)<=|Delta|/q1 since q1,q2 coprime. Hence Z<=8KM*G/q1, giving q1 X^2 Z/q2 <= N^o(1) X^2 K M^3/q <= N^o(1) X^2 M^4/Y. At the actual scales this squared-budget exponent is .64+.48-.56=.56, smaller than the required leading .8135.

For K>M*K0 use gcd(q2,t-t')<=sum_{d|q2,d|t-t'} d. For fixed m,m',k the condition q1*d|Delta puts k' in one residue modulo q1*d (m is a unit). The count is <=K/(q1*d)+1, up to a harmless block endpoint constant. With w<=1/K the sum weighted by d over all such pairs is <=N^o(1) M^2 (1/q1+q2/K). Thus q1 X^2 Z/q2 <=N^o(1)[X^2 M^2/q2 + q1 X^2 M^2/K] <=N^o(1)[X^2 M^2/q2 + q1 X^2 M/K0]. First term has exponent at most .64+.24-.5065=.3735. This pays the mean at the same upper bound; no assertion of exact cancellation of the mean or omission of low-gcd terms.

## 5. Actual factor availability, improved exponent and stop decision

Choose q1 as product of first 4996 primes of the already constructed fixed disjoint exponent-interval family. With r=32768, lo=.5977/(r-3), hi=.5978/(r+2), exact rational bounds give
 .0911 < 4996 lo <= log_N q1 <= 4996 hi < .0912,
 .5065 < (r-4996) lo <= log_N q2 <= (r-4996) hi < .5067.
This verifies q1<M and X<q2 on this family. No factor choice for arbitrary q is asserted. Since K0=q/Y>=N^(.0377-o(1)), the two leading squared exponents are <=.0912+.64+.12-.0377=.8135 and .32+.24+.5067/2=.81335. Consequently each actual rectangle with its full short variable and ALL additive frequency blocks has bound N^(.40675+o(1)), plus the paid primitive mean. The original Brun expansion and Abel prefix costs remain N^o(1). Sum over at most N^.5978 actual q (same coefficient norm<=1) gives N^(1.00455+o(1)). This is an improvement of the sufficient completion budget from the old 1.0167 (or conservative 1.0177), NOT a power saving below 1, NOT a log-saving bound on the .12 row. Since the original full target already has a trivial N^(1+o(1)) estimate from divisor bounds, do not call this a new strongest unconditional magnitude bound; the progress is in a specific cancellation mechanism and its precise remaining loss.

Ideal exact-exponent optimization with theta=.5978, x=.32, y=.56, s=.12: let a=log_N q1, so the leading squared exponents are 2x+s-(theta-y)+a and x+2s+(theta-a)/2. They balance at a=1367/15000, with exponent after square root 61/150=.406666..., total 15067/15000=1.004466... . Even that ideal budget is strictly above 1 by 67/15000. This is a limitation of these upper bounds, NOT a lower bound for the actual signed error. More tuning of q1 or a finer frequency partition alone cannot meet the required log precision. Stop this particular CRT/Cauchy route unless a new saving beyond these bounds is proved. Original actual low-gcd signed sum (or cheaper joint original mode bound) remains OPEN. The earlier twisted supplier route remains stopped, and the independently necessary F041 same-family application is still OPEN.

## 6. Actual finite regression (local Python, exact arithmetic)

Executed /tmp/b_ratio_check.py in local container; exit 0:
 PASS 120 cases; 3743060 noncolliding same-factor ordered pairs; 143795 collision pairs
 split 1367/15000 pointwise 61/150 total 15067/15000 excess 67/15000

Reproduce:
```python
from fractions import Fraction as F
from math import gcd
from collections import defaultdict
from random import Random
rng=Random(4320)
cases=pairs=collisions=0
for _ in range(120):
 q1,q2=rng.choice([(3,35),(5,21),(7,33),(11,35),(13,35),(5,77)])
 q=q1*q2; M=rng.randrange(q1,min(3*q1,q//3)+1); Y=rng.randrange(3,q+1); K0=F(q,Y); K=rng.randrange(1,q//2+1)
 ks=list(range(K,min(2*K,q//2+1))); ms=[m for m in range(M+1,2*M+1) if gcd(m,q)==1]
 w=min(F(1,K),1/K0)
 groups=defaultdict(list); energy=defaultdict(int)
 for k in ks:
  for m in ms:
   t=k*pow(m,-1,q)%q; groups[t%q1].append((k,m,t)); energy[t]+=1
 T=sum(q1%d==0 for d in range(1,q1+1)); Hq=sum((F(1,k) for k in range(1,q)),F(0))
 G=sum(len(v)**2 for v in groups.values())*w*w
 assert G<=2*F(M*M,q1)*T*Hq**2
 diag=sum(v*v for v in energy.values()); collisions+=diag
 off=mean=0
 for vs in groups.values():
  for k,m,t in vs:
   for l,n,u in vs:
    assert (t-u)%q1==0
    if t==u:continue
    delta=k*n-l*m
    assert delta%q1==0 and delta%q!=0
    assert gcd(q2,t-u)==gcd(q2,delta)
    assert gcd(q2,delta)<=abs(delta)//q1
    off+=1;mean+=gcd(q2,delta)
 assert sum(len(v)**2 for v in groups.values())==diag+off
 assert mean<=off*4*K*M//q1
 for d in [d for d in range(1,q2+1) if q2%d==0]:
  count=sum(1 for vs in groups.values() for k,m,t in vs for l,n,u in vs if (t-u)%d==0)
  assert count<=len(ms)**2*len(ks)*(len(ks)//(q1*d)+1)
 pairs+=off;cases+=1
s=F(12,100);x=F(32,100);y=F(56,100);theta=F(5978,10000);k0=theta-y
astar=(x+2*s+theta/2-(2*x+s-k0))*F(2,3)
D=2*x+s-k0+astar; O=x+2*s+(theta-astar)/2
assert D==O and D/2==F(61,150)
print('PASS',cases,'cases;',pairs,'noncolliding same-factor ordered pairs;',collisions,'collision pairs')
print('split',astar,'pointwise',D/2,'total',theta+D/2,'excess',theta+D/2-1)
```
The test verifies exact modular ratio identities, grouping and gcd pair counts and ideal exponent arithmetic, not asymptotic Weil cancellation, actual Full87 occupancy or Lean verification. The chosen finite examples include small q and nonunit frequencies; they are synthetic. Factor interval arithmetic separately computed exactly: q1 bounds 7465273/81912500 and 3733261/40962500; q2 bounds 41498311/81912500 and 20752627/40962500.

## 7. Terminal delta

S1 hUpper | F043 specific .12 row upper-polynomial signed residual | original full projection consumer and existing active raw algebraic remainder candidate | before: low-gcd signed oscillation missing, comparison gap paid on paper | reuse: original owner factorization, sharp Fourier, ordinary complete Weil and zero-mode Ramanujan, Brun gap payment | new mathematical reduction: joint ratio completion with quantified optimal budget above 1; no new paid residual slice | after: SAME unresolved low-gcd bound, stop this insufficient sufficient route | new Lean accepted/kernel declarations 0/0, new certified finite coverage 0, new closed S1/frozen formulas 0, root OPEN. No new compiler task, no repeated import, no new external inputs, no wrappers, no A/C/G19 changes. Supporting skill references previously unavailable. Next indispensable step is a genuine arithmetic cancellation gain on actual weights, or independently necessary original F041 same-family applicability; do not continue optimizing the same insufficient bound.
