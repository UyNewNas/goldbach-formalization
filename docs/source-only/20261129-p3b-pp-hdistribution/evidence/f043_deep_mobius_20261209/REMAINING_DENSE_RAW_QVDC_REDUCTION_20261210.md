# F043 remaining dense raw slice: actual occupancy and one-step q-van der Corput reduction

Baseline 57492bdfdfc5d0810e8ccbe78c65ee84e1ba29e4; S1 b=3/4, original F041/F043/S2 unchanged. This is a mathematical research note about the same remaining actual signed error, NOT a compiled Lean theorem or a new external assumption in the consumer. Stop retrying the blocked finite split: use exact algebraic difference full minus the already accepted paid slice for research; literal finite complement identity remains pending.

## 1. Minimal compiler probe result

Task 528312a5822341cc9619e7f801db1184, Slava Compile Env, timed out 65 s, exit 137; only output /workspace/b-f043-split-defs-20261210-2GCPlv and ---IMPORT---. It never reached ---DEFS---. This establishes a blocker even for the import-only check of P3BActualRawBand5978 (plus #check), not a diagnosis of a particular sum tactic or OOM. Queue wait before execution was about 378 s. No new compile jobs, no cancellation of other jobs. Preserve all prior accepted sources/objects. No independent check this round.

## 2. Actual dense row remaining after the already accepted slice

Source rechecked: ImbalancedChen/HistoricalThirdCoarsePolicy.lean: initial(e)=extendedDistributionCap-2e; ImbalancedChen/BufferedFirstCubeGeometry.lean: extendedDistributionCap=299/500=.598. For 0<=e<=.0001, .5978<=initial(e). This is the literal inherited historical cap, NOT a new bound for every attached physical modulus or every later action.

Retain the exact 32768-prime even raw family of NONCLUSTERED_FALLBACK_OBSTRUCTION_20261210 and ACTUAL_DENSE_TWO_LONG_BAND_OCCUPANCY_20261210, with disjoint fixed exponent intervals strictly inside (t,U) subset (.5977/(32768-3), .5978/(32768+2)), avoiding the original mesh endpoints. Same original parameter conditions delta>0, d.m>=1, e<=.0001, omega<=1/60000, ell>0, tau>0 and original moving geometry; these scope this witness, not extra assumptions on the terminal. Source proofs P3BOriginalFull87FallbackWitness.keeps_cluster_prefix, P3BHistoricalThirdFallbackWitness.historical_word_outside_medium and rho_one_of_even_raw_word apply unchanged. For sufficiently large N, q in (N^.5977,N^.5978), q>max(D,R), small factor 1, rho=1, all owner masks complementary by eventually_large_raw_word_in_owner_complement. Positive limiting harmonic mass as before, with no numerical lower bound claimed.

Change ONLY the occupied HB example, to primes p,r,v in (2^(120j),2^(120j+1)], (2^(320j),2^(320j+1)], (2^(560j),2^(560j+1)] and N=2prv. Same original orders 0,0, pairs ([owner p,owner r],[unit,owner v]), roles [mobius,logarithm] in each group, retained xi=0. Coordinate exponents .44,.56: .44-.75*.56=.02>0; product N/2; p^3<pr since .36<.44. Chart rough cutoff N^o(1), original medium p exponent .12 strictly inside original selected window (zeta<=.001), unique nonzero block coefficients -log r,log v, complementary owner of rv. Same occupied chart argument as ACTUAL_DENSE_TWO_LONG_BAND_OCCUPANCY. All q in the fixed prime family are coprime to N because p,r,v exponents much larger than any factor of q. Thus actual nonzero elementary term at x=N/2 and primitive kernel -1/phi(q), not a lower bound for summed discrepancy. Unlike previous .101 row, frozen short exponent .12 > .102, old wideBrun and band5978Eligible both fail; old one-long frozen product .44 or .68 also fails. The entire witnessed dense family stays in the algebraic remainder (paid slice empty on this row). Fixed rank eventually below 80 loglog N, prior log-sparse masks cannot remove positive limiting harmonic mass. Original absolute two-long completion budget .12+1.5*.5978=1.0167 fails; merely finishing finite split or extending .5978 to .598 does not pay this row.

## 3. New exact analytic subnode: complete shifted inverse correlation

For each q in the same family, let r1 be the product of the first 10923 of the 32768 fixed interval factors, r2=q/r1. Squarefree and coprime, uniform bounds N^.199<r1<N^.201 and N^.396<r2<N^.400 (exact rational checks below). Here r1,r2 are factors of modulus q, distinct from prime r of the occupied row. Short variable mass M=N^(.12+o(1)); shorter free long slot X=N^(.32+o(1)); other free slot Y=N^(.56+o(1)). These are actual scales, not arbitrary newly imposed coefficient patterns.

For p0 prime and h nonzero modulo p0, t=x/(x+h) bijects x!=0,-h with t!=0,1 and
  1/x - 1/(x+h) = (t+t^(-1)-2)/h (mod p0).
Therefore the complete untwisted difference-of-inverses phase is a standard Kloosterman sum minus one term. For e_p(t)=exp(2pi i t/p), the correlation with phase c(1/(x+h)-1/x) is e_p(2c/h) K_p(-c/h,-c/h)-1. This exact zero-twist reduction can reuse the existing completeKloosterman_weil in ImbalancedChen/Part3CompletedReciprocalWeil.lean. With a nonzero additive completion frequency k, the phase also contains k*x=k*h*t/(1-t). The zero-twist identity DOES NOT pay the nonzero frequencies: there is an extra pole at t=1.

Define the precise missing supplier (not added to any theorem premise):
  |sum_{x mod p0, x(x+h)!=0} e_p0(c((x+h)^(-1)-x^(-1))+k*x)| <= C sqrt(p0)
for every k mod p0 and c,h units, with absolute C. Degenerate c*h=0 bounded trivially by p0. General rational-function Weil bounds in classical literature are candidates for this specific sum; nonzero simple poles rule out an Artin-Schreier constant phase. Public research references (not approved manuscript input): Polymath, New equidistribution estimates of Zhang type, arXiv:1402.0811, section 4; Merikoski, On the largest square divisor of shifted primes, arXiv:1907.02246, q-van der Corput method. Only the ordinary Kloosterman Weil supplier was verified in the project source this round. Do not silently treat general rational Weil as an available pinned declaration or insert new axiom/external input. Next audit this exact supplier against original manuscript's classical boundary; if unavailable, record it and stop this path absent approved reuse or proof.

## 4. Why this specific supplier would pay the actual previously unpaid row

The following is a conditional source-level reduction and arithmetic budget, not a proved new manuscript payment. Fix a unit frozen multiplier m (including Brun divisors when present; nonunit multiplier makes both original kernel terms zero). Set b=N/m mod q. For right-closed intervals I,J, lengths <=X, <=Y, let C_I,C_J count q-units and Jhat(k)=sum_{v in J}e_q(-kv). The exact congruence-minus-primitive-mean rectangle error is
 E= (1/q) sum_{k!=0} Jhat(k) sum_{n in I,(n,q)=1} e_q(k b /n)
       + C_I*(|J|/q-C_J/phi(q)).
By inclusion-exclusion C_J=|J|phi(q)/q+O(tau(q)); the last term is O(X*tau(q)/phi(q)). No independent mean approximation is substituted for the exact mean.

CRT writes the reciprocal phase as f1(n) f2(n) with each factor supported on units of r_i, |f_i|<=1 and period r_i. For a prefix of length H<=X, if H<r1 use the trivial bound H<=r1; otherwise choose K=floor(H/r1)>=1. Exact shift averaging over j=1..K, Cauchy over at most H+Kr1 positions, f1 preserved under shift r1, yields
 |S|^2 <= (H+Kr1)/K^2 * (K H + 2 sum_{h=1}^{K-1}(K-h)*|C_h|),
 C_h=sum_{n in I intersect (I-hr1)} f2(n+hr1)*conj(f2(n)).
The overlap is an interval of length<=H<r2, so standard finite Fourier completion and the missing prime bound, CRT and gcd handling would give
 |C_h| <= C^omega(r2)*sqrt(r2)*sqrt(gcd(r2,c*h)) * O(1+log r2).
Here c is the r2 local reciprocal frequency, differing from k by a unit, hence gcd(r2,c)=gcd(r2,k); r1 coprime r2. Average over h using gcd(r2,c*h)<=gcd(r2,c)gcd(r2,h) and
 sum_{h<=K}sqrt(gcd(r2,h)) <= K sum_{d|r2}d^(-1/2) <= K*tau(r2).
Then, uniformly over all prefixes H<=X,
 |S| <= N^o(1) (sqrt(X*r1)+sqrt(X)*r2^(1/4)*gcd(r2,k)^(1/4)).
(The trivial H<r1 case fits as X>r1.) Complete the other interval using the already used geometric Fourier bound |Jhat(k)|/q << 1/min(k,q-k). The factor gcd(r2,k)^(1/4) is harmless in the weighted frequency sum: dominate by sum_{d|r2,d|k}d^(1/4), pair k and q-k since d|q, and sum harmonic multiples to obtain O((1+log q) sum_{d|r2}d^(-3/4))=N^o(1). Fixed rank and divisor subpower suffice; no claim of a saving for arbitrary q or arbitrary smoothness.

Thus the rectangle completion cost on THIS factorizable modulus family would be N^(max((.32+.201)/2,.32/2+.400/4)+o(1))=N^(.2605+o(1)), instead of N^(.2989+o(1)). It is uniform over original quotient prefixes for all frozen multipliers; if a divisor quotient empty, its error is zero. Original Abel/Brun expansions cost only N^o(1) using original rough cutoff and gap factorial estimate. The sum of absolute original modulus coefficients <= number of q<=N^.5978, and total frozen short mass N^(.12+o(1)), so completion exponent becomes
 .12+.5978+.2605=.9783 <1.
Gap primitive mean still paid by the original N/log^A reserve. Common-owner mask recombination is exact on this family, using the same owner sum argument in P3BActualRawBand5978; no new owner rectangles needed. This would give a strict margin .0217 and arbitrary fixed log precision for the specific actual dense family even though the old .5978 eligibility fails. But this is ONLY a reduction to the identified twisted correlation supplier, not a new accepted estimate; neither mathematical admission of that input nor Lean verification has occurred. It does not solve the remaining general dense signed sum or F041.

## 5. Exact integer/rational regression (executed in local container)

```python
from fractions import Fraction as F
r=32768;k=10923;lo=F(5977,10000)/(r-3);hi=F(5978,10000)/(r+2)
assert F(199,1000)<k*lo<k*hi<F(201,1000)
assert F(396,1000)<(r-k)*lo<(r-k)*hi<F(400,1000)
s=F(12,100);u=F(32,100);theta=F(5978,10000)
new=max((u+F(201,1000))/2,u/2+F(400,1000)/4)
old=s+3*theta/2;total=s+theta+new
assert old>1 and total<1
n=0
for p in (3,5,7,11,13,17,19,23,29,31):
 for h in range(1,p):
  ts=[]
  for x in range(1,p):
   if (x+h)%p==0:continue
   t=x*pow((x+h)%p,-1,p)%p;ts.append(t)
   assert (pow(x,-1,p)-pow((x+h)%p,-1,p)-pow(h,-1,p)*(t+pow(t,-1,p)-2))%p==0
   n+=1
  assert set(ts)==set(range(2,p)) and len(ts)==p-2
print('factor bounds',k*lo,k*hi,(r-k)*lo,(r-k)*hi)
print('old',old,'new pointwise',new,'new total',total,'margin',1-total,'CRT phase cases',n,'PASS')
```
Actual exit 0:
```
factor bounds 65286771/327650000 32648847/163850000 26113513/65530000 13058941/32770000
old 10167/10000 new pointwise 521/2000 new total 9783/10000 margin 217/10000 CRT phase cases 2900 PASS
```
Regression checks exact rational inequalities and finite modular substitution only, not the twisted bound or asymptotic statement. No new Lean acceptance or formula closure. New actual residual witness (source-level) and a precise conditional off-diagonal correlation reduction. No modification A/C/G19, no new external inputs accepted. Next minimum: check if twisted two-pole completion already lies in approved original Weil input; if not, retain OPEN, no automatic generalization. Keep exact algebraic residual and pending literal split identity separately.
