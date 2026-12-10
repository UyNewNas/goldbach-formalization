# F043 — middle frequency payment by Cauchy in the modulus and additive reciprocity

Baseline 868ed85235ef083a655e265800e5c6031fbe7041. Active S1 b=3/4; frozen F041/F043 and S2 unchanged. Source-level mathematical estimate, NOT Lean acceptance. Restrict to exactly the already locked .12 occupied row and fixed dense 32768-prime .5977–.5978 modulus subfamily of ADAPTIVE_FOURIER_TAIL_PAYMENT_20261210.md. No new external theorem. The middle-band estimate does not need the factorability of the moduli, but no expansion of claimed scope here.

## 1. Original consumer and exact finite expression

Reuse owner-preserving retained rectangles (OWNER_TWO_LONG_BAND_PAYMENT_20261210.md), full Brun gap payment (DIRECT_FULL_BRUN_GAP_PAYMENT_20261210.md), exact Fourier expansion/primitive mean (JOINT_SHORT_FOURIER_RATIO_CRT_BUDGET_20261210.md). P3BActualMediumAtomSum.lean blob 4768e62e8e0cd4d01469285078afa2823f1145fb and P3BActualMediumComplement.lean blob 16ee4a5c8abeaffd702c68da834cc9bfa44d8be7, attachMediumOwner_beta_eq_mixed_sum: the fixed owner predicate and Mellin profiles depend on original occurrence products, not on q. In this selected slot pattern both free slots are in the complement; retained rectangles are common to m and q, with owner fixed. Original q-dependent rho and physical/coprime/owner-complement masks stay in the exact signed sum. No claim that arbitrary rows have this property. After original Brun divisor expansion and Abel interval prefix decomposition, each retained constituent has fixed positive multiplier c (product of the two selected Brun divisors), c=N^o(1), short m in (M,2M] with M=N^(.12+o(1)), n in the quotient subinterval of (X0/d,2X0/d] with X0=N^(.32+o(1)), d|c; thus n between N^(.32-o(1)) and N^(.32+o(1)) whenever nonempty. Number of n <= X=N^(.32+o(1)). Third interval J has endpoint scale Y=N^(.56+o(1)). Fixed original profiles a(m),f(n) have norm <=1; coefficients and intervals independent of q for this fixed constituent. P3BSharpTwoLongMellin.lean blob a5a9e1ad4c6f9b9fea3f19b5c7a3fa865090c5b6 has the original weighted prefix expansion. All variations, rectangle count, divisor choices N^o(1). Do not sum a uniform bound over arbitrary q-dependent interval choices.

On a dyadic modulus interval [Q,2Q), intersect original modulus family and band. Q between N^(.5977-o(1)) and N^(.5978+o(1)); number of intervals O(log N). Middle dyadic frequency block K<|k|<2K with endpoints taken as K<=|k|<2K, N^.030<K<N^.073. Since 2K<q/2 eventually the frequency list is fixed across q (a final clipping is unnecessary here). Both signs handled separately. Exact nonzero Fourier constituent:
 S = sum_q rho(q) sum_m a(m) sum_k d_q(k) sum_{n in I, (cmn,q)=1} f(n) e_q(N k * inverse(cmn mod q)).
Here d_q(k)=q^-1 sum_{v in J} e_q(-kv), |d_q(k)|<=1/K up to an absolute constant. Nonunit c,m terms are zero by original primitive congruence and mean; the exact primitive mean zero mode was already paid, not dropped. Write A=N k (signed nonzero), B_n=cmn. Triangle only over m,k and absolute q sum, preserving f(n) INSIDE:
 |S| <= (C/K) sum_m sum_k sum_{Q<=q<2Q} |T_q(m,k)|,
 T_q= sum_{n in I,(q,B_n)=1} f(n) e_q(A inverse B_n).
Drop actual q mask only in the nonnegative absolute majorant, extending to all positive integer q in the band. This is not a replacement of the original signed weight. Cauchy in q yields
 sum_q |T_q| <= Q^(1/2) (sum_q |T_q|²)^(1/2)
(up to harmless endpoint constants). Uniform estimate for fixed m,k,c is sufficient; K terms and 1/K cancel. Unlike previous CRT route, the second moment is in modulus q, not in n for each fixed q.

## 2. Exact reciprocal phase and ordinary completion

For gcd(q,B_n)=1, additive reciprocity is the elementary identity
 e_q(A inverse B_n)=e_{B_n}(-A inverse q) e(A/(B_n q)).
Follows from inverse congruences and integer numerator. Expand squared T over n,n'. Diagonal <=Q X. For n!=n' put g=gcd(n,n'), a=n/g, b=n'/g, L=cmg a b=cm lcm(n,n'), C=A(b-a). Then (q,B_n)=(q,B_n')=1 iff gcd(q,L)=1, and exact pair phase is
 e_L(-C inverse q) e(C/(L q)).
Indeed 1/B_n-1/B_n'=(b-a)/L and inverses of q modulo both B_n,B_n' are restrictions of inverse q modulo L. Thus the nonconstant part modulo L has ONE inverse variable, not the previously stopped twisted two-inverse sum. No extra Weil input. L<=N^(.76+o(1)), uniformly, and |C|/L=|A| |1/(cmn)-1/(cmn')| <= O(N K/(cm n_min)).

For every subinterval H of [Q,2Q), complete reciprocal sum on units modulo L by the original ordinary Weil result. Existing actual source ImbalancedChen/Part3CompletedReciprocalWeil.lean (root path, blob 43c2ce0883694f1c5230de154be551c4a8d64589): norm_completeKloosterman_le_divisor_weight (line 71; uses completeKloosterman_weil), completeKloosterman_zero_left_norm_le_gcd (line 303). With sharp interval Fourier coefficient bound and divisor harmonic sum, this gives
 |sum_{q in H,(q,L)=1} e_L(-C inverse q)| <= N^o(1) sqrt(L) + O((Q/L) gcd(L,C)).
Valid even if interval longer than L: nonzero frequencies have normalized geometric sum <=1/min(r,L-r) regardless of complete periods, and zero frequency coefficient is length/L <=O(Q/L). L can be nonsquarefree; existing bound covers arbitrary positive modulus. C nonzero because k!=0,n!=n'. No need C or n coprime N.

Partial summation of e(C/(L q)) costs at most
 V=O(1+|C|/(L Q)) <= N^(.0353+o(1)),
since 1+.073-.5977-.12-.32=.0353. Use variation uniformly over q prefixes; no interchange of q-dependent coefficient with a fixed one (d_q(k) was already bounded outside). Thus
 sum_q |T_q|² <= O(Q X)+N^o(1) V [X² N^.38 + Q sum_{n!=n'} gcd(L,C)/L].
This is an actual upper bound for the positive second moment, with all signed pair terms bounded only after exact expansion.

## 3. Zero completion frequency, including target collisions

Since ab|L and gcd(ab,b-a)=1,
 gcd(L,C)/L <= gcd(ab,C)/(ab)=gcd(ab,A)/(ab)
 <= gcd(a,A)gcd(b,A)/(ab).
Here first inequality follows from reduced denominator or gcd(L,C)<= (L/(ab))*gcd(ab,C); works for all cmg, not just coprime multipliers. Thus no generic removal of gcd(N,n) is necessary. For each g<=2X0 (or the actual upper endpoint), sum over 1<=a,b<=2X0/g, discarding coprime constraint only in nonnegative majorant:
 sum_{a<=H} gcd(a,|A|)/a <= sum_{d||A|} d sum_{a<=H,d|a}1/a <= tau(|A|)(1+log H).
Square this and sum over g gives sum_{n!=n'} gcd(L,C)/L <= N^(.32+o(1)) since |A|<=N^(1.073+o(1)) and the original divisor subpower bound applies uniformly. Diagonal already separately counted. Therefore the zero completion term Q X N^o(1) is paid; no assumption of independent mean or discarded Ramanujan correction.

## 4. Exponent and exact local conclusion

Second moment <= N^(max(.5978+.32, 2*.32+.76/2)+.0353+o(1)) = N^(1.0553+o(1)).
After Cauchy in q, summation over m and K frequencies with factor 1/K:
 |S| <= N^(.12+(.5978+1.0553)/2+o(1)) = N^(.94655+o(1)).
Margin .05345. This controls all previously unpaid middle dyadic frequency blocks, with both signs and original retained rectangle/Brun/Abel costs N^o(1). The earlier two tails have .99955 and .99875; their exact arithmetic was rechecked (4385 factors q1 exponents .079991286..–.079992463.. and 6250 factors .114012665..–.114014343..; complementary exponents in stated bounds). Combining the three disjoint dyadic lower-endpoint ranges with paid zero frequency, full Brun comparison gap and omitted owner strip yields arbitrary fixed log accuracy on the specific retained .12 row, fixed owner and previously witnessed modulus subfamily, at source level. Count this local slice once, not a new global estimate or full .12 row across all moduli. No claim of actual nonzero contribution or certified finite coverage. Full original residual (all other occupied rows, other modulus families, finite exact consumer integration) and F041 remain OPEN. This resolves the middle-frequency mathematical blocker of that LOCAL sufficient route without invoking the stopped twisted Weil theorem or requiring intrafibre Mobius cancellation. Proof needs independent review and Lean implementation/acceptance before any formal status change.

## 5. Executed local regression

Python3 exact Fraction modular identities/gcd bounds and exponent arithmetic, seed4351. Actual exit0:
PASS 31800 reciprocity identities; 16266 ordered gcd pairs; 16266 zero-mode checks
variation 353/10000 second moment 10553/10000 total 18931/20000 margin 1069/20000

Reproduction:
```python
from fractions import Fraction as F
from math import gcd,lcm
from random import Random
r=Random(4351)
count=zero=pair=0
for _ in range(160):
 N=2*r.randrange(20,500);k=r.randrange(1,25);c=r.randrange(1,5);m=r.randrange(2,12);X=r.randrange(3,18);Q=r.randrange(20,90);A=N*k
 ns=list(range(X+1,2*X+1))
 for n in ns:
  for q in range(Q,2*Q):
   B=c*m*n
   if gcd(B,q)!=1:continue
   assert (F(A*pow(B,-1,q),q)+F(A*pow(q,-1,B),B)-F(A,B*q)).denominator==1
   count+=1
 z=F(0);bound=F(0)
 for n in ns:
  for nn in ns:
   if n==nn:continue
   g=gcd(n,nn);a=n//g;b=nn//g;L=c*m*lcm(n,nn);C=A*(b-a)
   assert gcd(a,b)==1 and gcd(a*b,b-a)==1
   v=F(gcd(L,C),L);u=F(gcd(a,A)*gcd(b,A),a*b)
   assert v<=u
   z+=v;bound+=u;pair+=1
   for q in (Q,Q+1,2*Q-1):
    if gcd(q,L)!=1:continue
    assert (F(A*pow(c*m*n,-1,q)-A*pow(c*m*nn,-1,q),q)+F(C*pow(q,-1,L),L)-F(C,L*q)).denominator==1
   zero+=1
 divs=sum(A%d==0 for d in range(1,A+1))
 assert z<=bound<=4*(2*X)*divs**2
s,x,y,tlo,thi,khi=map(F,['.12','.32','.56','.5977','.5978','.073'])
var=1+khi-tlo-s-x
second=max(thi+x,2*x+(s+2*x)/2)+max(F(0),var)
total=s+(thi+second)/2
assert var==F('.0353') and total==F('.94655')<1
print('PASS',count,'reciprocity identities;',pair,'ordered gcd pairs;',zero,'zero-mode checks')
print('variation',var,'second moment',second,'total',total,'margin',1-total)
```
Synthetic finite identities and arithmetic only, not actual Full87 certification or a proof of asymptotic Weil theorem. No compiler submitted (F041 worker/cache blocker unchanged). No compatible cache migration attempted this checkpoint. Prior accepted sources/objects preserved.

Terminal delta: S1 hUpper | F043 specific .12 row middle frequency | original full projection / active algebraic remainder consumer | before local tails paid, middle open | reuse original owner, profiles, ordinary complete Weil, Ramanujan-gcd, divisor moments and full gap | after all three local frequency ranges paid on paper, exact consumer implementation and other residual rows/moduli remain open | new Lean/kernel declarations 0, certified finite coverage 0, S1/frozen F closures 0 | next audit this derivation and implement direct actual consumer when compatible compiler healthy; do not repeat paid local math. No new external input, no A/C/G19 edits, no scope expansion. Main skill read. 
