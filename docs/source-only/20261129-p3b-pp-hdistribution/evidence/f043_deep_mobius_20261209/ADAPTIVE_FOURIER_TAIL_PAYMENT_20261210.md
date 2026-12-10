# F043 — adaptive CRT payments of low/high additive Fourier tails

Baseline 28aa47205fa5b2651d41b36a2986bfc7b673970c. S1 b=3/4; frozen F041/F043 and S2 unchanged. New source-level mathematical payment of two frequency ranges in the already locked actual .12 occupied row and fixed dense 32768-prime .5977–.5978 modulus subfamily. NOT Lean acceptance, whole row closure, or a claim covering other rows/moduli. No new classical input.

## Reuse and exact target
Use JOINT_SHORT_FOURIER_RATIO_CRT_BUDGET_20261210.md (8b4e324e) and SHORT_MOBIUS_SINGLETON_RATIO_OBSTRUCTION_20261210.md (cae2c00f). Retain original physical owner, normalized short coefficients a(m), free intervals after literal Brun/Abel expansion, exact primitive mean correction, original q masks and signed Fourier sum. M=N^(.12+o(1)), X<=N^(.32+o(1)), Y<=N^(.56+o(1)), q in fixed original band. Use endpoint Y=N^(.56+o(1)) even for shorter prefixes. Full gap paid on paper by DIRECT_FULL_BRUN_GAP_PAYMENT_20261210.md. Do not double count. All rectangle/Brun/Abel variations, divisor factors, number of frequency blocks cost N^o(1), as previously justified.

For one sign and dyadic |k| in [K,2K) clipped to nonzero signed representatives, let d(k)=q^-1 sum_{v in J} e_q(-kv), K0=q/Y, w=min(1/K0,1/K). A(t) and B(t) are exactly the prior signed ratio and its absolute majorant, ratio k/m mod q. Set D=sum_t B(t)^2 and G=sum_{t=t' mod q1} B(t)B(t'), q=q1*q2 with q1<M and X<q2. Prior ordinary Weil completion gives
 |S_K|² <= N^o(1) [q1 X² D + q1 X sqrt(q2) G] + q1 X² Z/q2,
 Z=sum_{same group, distinct t mod q} B(t)B(t') gcd(q2,t-t').
No new input. The zero mode primitive mean is paid as in prior note.

## 1. Retain sharp K dependence in existing counts
If 8KM<q, ratio equality modulo q is exact integer ratio equality, so D<=N^o(1) M K w² by prior reduced-fraction count. Otherwise D<=M² K w² up to endpoint constants by solving uniquely for k' modulo q (block length <=q). In contrast to prior uniform D<=N^o(1) M/K0, retain the sharper low K and high K bounds.
For G, fix g=gcd(k,q1)=gcd(k',q1). For each k,k',m, m' in one residue modulo q1/g, at most 2Mg/q1 since q1<M. Number of k in the block divisible by g <=2K/g (zero if g>2K). Thus G <= 8 M² K² w²/q1 * sum_{g|q1}1/g. In particular
 G <= N^o(1) M²/q1 * min(1,K/K0)^2.
This is the key new small-frequency refinement; no cancellation inside ratio fibres assumed, hence consistent with the earlier singleton obstruction near K0.

For Z reuse two prior estimates without uniformizing K:
 (a) Z <= 8KM G/q1 from nonzero cross difference divisible by q1 (distinct t, gcd(m m',q)=1), so contribution <=N^o(1) X² K M³/q using G<=N^o(1)M²/q1;
 (b) for w<=1/K, divisor counting gives Z<=N^o(1)M²(1/q1+q2/K), so contribution <=N^o(1)(X² M²/q2 + q1 X² M²/K).
These preserve the exact Ramanujan correction, not an omitted mean.

## 2. Low tail: dyadic block lower endpoint K <= N^.030
Use first 4385 factors of the same original ordered 32768-prime family. Exact interval bounds with lo=.5977/(32768-3), hi=.5978/(32768+2) imply .0799<log_N q1<.0800, .5177<log_N q2<.5178. Thus q1<M, X<q2, K0>=N^(.0377-o(1)), and 8KM<q eventually.
D<=N^o(1) M K/K0²; G<=N^o(1) M²/q1*(K/K0)^2.
The squared leading exponents are at most:
 diagonal .0800+.64+.12+.030-2*.0377=.7946;
 nonzero completion .32+.24+.5178/2+2*(.030-.0377)=.8035;
 zero completion using (a) .64+.36+.030-.5977=.4323.
All < .8044=2*(1-.5978). Summing original moduli by triangle and all original subpower costs gives N^(.5978+.8035/2+o(1))=N^(.99955+o(1)). This pays the LOW frequency blocks for the specific retained local expansion to arbitrary fixed logarithmic accuracy. Includes K=1, either sign, and truncated short prefixes.

## 3. High tail: dyadic block lower endpoint K >= N^.073
Use first 6250 original factors: .1140<log_N q1<.1141, .4837<log_N q2<.4838. Again q1<M and X<q2. Since w<=1/K, in the small-ratio regime D<=N^o(1)M/K; in the other regime 8KM>=q implies D<=M²/K<=N^o(1)M³/q. Squared diagonal exponents at most .1141+.64+.12-.073=.8011 or .1141+.64+.36-.5977=.5164. Nonzero completion exponent <=.32+.24+.4838/2=.8019. For K<=N^.3 use (a) with exponent .64+.36+.3-.5977=.7023. Otherwise (b) gives exponents .64+.24-.4837=.3963 and .1141+.64+.24-.3=.6941. All < .8044.
Total high bound N^(.5978+.8019/2+o(1))=N^(.99875+o(1)). This covers ALL high dyadic blocks of the particular constituent, including high-ratio wraparound and nonunit k, and both signs; no twisted Weil bound. CRT factorization differs across frequency blocks, but original signed expression is split exactly first, so this is permitted in the upper bound, not changing q or its weight.

## 4. Exact remaining obstruction
Only the dyadic block lower endpoints N^.030<K<N^.073 remain unpaid by this particular Fourier completion strategy. These include the significant K~q/Y on the full-length v interval, so the prior singleton obstruction remains relevant. Do not claim the remaining frequency range is small in actual mass or that all low-gcd pairs are controlled. This is a genuine paid tail, not merely a tighter bound on an auxiliary budget still above 1; nevertheless the whole local row and full F043 remain OPEN. High individual/joint gcd payments from earlier two-long completion are a separate exact decomposition; do not count overlap as disjoint coverage. Need genuine cross-fibre or modulus signed cancellation in the middle, not further partitioning alone. No automatic restart of unapproved twisted rational Weil.

## 5. Executed local exact regression
Python3, Fraction, Random seed4345, exit0. Exact factor and exponent arithmetic, plus 180 synthetic composite-modulus ratio counts. Reproduction:
```python
from fractions import Fraction as F
from math import gcd
from collections import defaultdict
from random import Random
r=32768;lo=F('.5977')/(r-3);hi=F('.5978')/(r+2)
assert F('.0799')<4385*lo<4385*hi<F('.08')
assert F('.5177')<(r-4385)*lo<(r-4385)*hi<F('.5178')
assert F('.114')<6250*lo<6250*hi<F('.1141')
assert F('.4837')<(r-6250)*lo<(r-6250)*hi<F('.4838')
s,x,y,theta=map(F,['.12','.32','.56','.5978']); k0=F('.0377'); crit=2*(1-theta)
lowD=F('.08')+2*x+s+F('.03')-2*k0
lowO=x+2*s+F('.5178')/2+2*(F('.03')-k0)
highD=F('.1141')+2*x+s-F('.073')
highD2=F('.1141')+2*x+3*s-F('.5977')
highO=x+2*s+F('.4838')/2
lowZ=2*x+3*s+F('.03')-F('.5977')
highZ1=2*x+3*s+F('.3')-F('.5977')
highZ2=max(2*x+2*s-F('.4837'),F('.1141')+2*x+2*s-F('.3'))
assert max(lowD,lowO,lowZ)<crit and max(highD,highD2,highO,highZ1,highZ2)<crit
print('low squared',lowD,lowO,lowZ,'total',theta+max(lowD,lowO,lowZ)/2)
print('high squared',highD,highD2,highO,highZ1,highZ2,'total',theta+max(highD,highD2,highO,highZ1,highZ2)/2)
rng=Random(4345); cases=collisions=group_pairs=0
for _ in range(180):
 q1,q2=rng.choice([(3,35),(5,77),(7,55),(11,39),(13,35),(5,143)])
 q=q1*q2;M=rng.randint(q1+1,3*q1);K=rng.randint(1,q//2);Y=rng.randint(1,q);w=min(F(Y,q),F(1,K))
 ks=range(K,min(2*K,q//2+1));ms=[m for m in range(M+1,2*M+1) if gcd(m,q)==1]
 groups=defaultdict(int);freq=defaultdict(int)
 for k in ks:
  for m in ms:
   t=k*pow(m,-1,q)%q;freq[t]+=1;groups[t%q1]+=1
 G=sum(v*v for v in groups.values());D=sum(v*v for v in freq.values());ds=[g for g in range(1,q1+1) if q1%g==0]
 assert G<=8*F(M*M*K*K,q1)*sum(F(1,g) for g in ds)
 if 8*K*M<q:
  assert D<=8*M*K*sum(F(1,j) for j in range(1,2*min(M,K)+1))
 else:assert D<=M*M*K
 cases+=1;collisions+=D;group_pairs+=G
print('PASS',cases,'synthetic cases;',collisions,'ratio collision pairs;',group_pairs,'same-group pairs')
```
Actual output:
```
low squared 3973/5000 1607/2000 4323/10000 total 19991/20000
high squared 8011/10000 1291/2500 8019/10000 7023/10000 6941/10000 total 799/800
PASS 180 synthetic cases; 257570 ratio collision pairs; 10077482 same-group pairs
```
Synthetic count regression does not check asymptotic Weil estimates, actual Full87 execution, Lean certification, or actual total Fourier mass.

Terminal delta: S1 hUpper | F043 .12 row literal signed residual | existing full projection / active algebraic remainder consumer | before all frequency blocks in insufficient uniform CRT budget | reuse actual owner, normalized role weights, ordinary Weil, ratio collision and Ramanujan counts, full Brun gap payment | after two dyadic tails paid on paper, middle remains OPEN | new accepted Lean declarations 0, new certified finite coverage 0, S1/frozen closures 0. No compile submitted because F041 integration remains I/O-blocked; no compatible cache migration tested this round. Prior accepted artifacts preserved; no A/C/G19 edits. Skill reread. Next indispensable mathematical step genuine signed cancellation in middle frequencies, otherwise stop this approach. No new external inputs.