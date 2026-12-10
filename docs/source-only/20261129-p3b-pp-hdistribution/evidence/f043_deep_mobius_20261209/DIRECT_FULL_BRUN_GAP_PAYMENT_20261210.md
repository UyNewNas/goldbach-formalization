# F043 — direct full Brun gap payment by actual product support and divisor moments

Baseline d3e16f98ffc9cfe6f4d4b9f4a0e9fcea3a00fe5e. Active S1 b=3/4, original F041/F043 and S2 unchanged. Mathematical source-level estimate, NOT Lean acceptance or full residual closure. Scope: the same actual .12 occupied row and dense raw .5977--.5978 modulus band, the same two free one/log slots and literal frozen HB weights and owner restrictions as TWO_LONG_LARGE_ADDITIVE_GCD_PAYMENT_20261210.md. No new external classical input. This removes the separate low-gcd gap estimate from that sufficient route; it does not pay the upper polynomial low-gcd signed correlation.

## 1. Reuse of existing exact inputs

Read P3BSharpTwoLongRough.norm_twoLongJointError_Ioc_rough_le (blob 9e1ff0153a49ce01c8578e8df579bd082684ea96), P3BSharpTwoLongBrun (blob 413322ea8ac6bae591bf39c54bf70824bf5355ce), P3BSharpBrunMean.sum_brunGap_Ioc_le (blob 7c9104753cb99f0a4ece4c788d0519131279b7ec), P3BSharpTwoLongReserve (blob 74aaeb71734acd11696dad0c3e082eb932c2d4c7), Part3TwoLongRoughSigned (blob e1ebe2d5fa05e890c04ec3ef3a90220e302f58a1). Reuse the existing original Brun comparison and factorial budget, not a new prime theorem. As in OWNER_TWO_LONG_BAND_PAYMENT_20261210.md, the actual occupied row has at most 12 positive normalized occurrence slots, all normalized weights norm<=1, two free one/log slots of upper endpoints X,Y, other slots frozen with number of possible tuples <=M (product of lower endpoints, unit slots counted once). Occupancy and original product carrier imply M X Y << N (fixed dyadic factors). The original owner-preserving rectangles are disjoint for each fixed frozen tuple, and omitted rough owner strips are already paid on paper. Use exactly the retained union, with the actual owner/cell/q masks unchanged. Do not count one tuple multiple times when summing rectangle errors.

Write P for original set of primes <= chart rough cutoff; h=brunRank N (even), R(n)=brunRoughIndicator P n, U(n)=brunProjector P h n, G(n)=U(n)-brunProjector P (h+1) n. For positive n, the original even Brun comparison gives 0<=R<=U, 0<=U-R<=G, and G is a sum of divisibility indicators of distinct squarefree products of h+1 primes of P. The upper polynomial also sums coefficients of modulus 1 on a subset of positive divisors of n. Thus 0<=U(n),G(n)<=tau(n), using distinct prime subsets and unique factorization. Define epsilon=(sum_{p in P}1/p)^(h+1)/(h+1)!. Existing sum_brunGap_Ioc_le shows sum_{1<=n<=X} G(n)<=X*epsilon; since G is nonnegative integral, #{n<=X:G(n)!=0}<=X*epsilon. Same at Y. The original eventually_brun_factorial_logAccuracy allows epsilon=O_B(log(N)^(-B)) for every fixed B with the ORIGINAL h and cutoff (constant/threshold chosen before actual row). No change to truncation order.

## 2. Direct payment on the original physical product

Pointwise:
  0 <= U(n)U(v)-R(n)R(v) <= G(n)U(v)+U(n)G(v) = Gap(n,v).
Gap is zero unless G(n) or G(v) is nonzero, and 0<=Gap<=2 tau(n)tau(v).
In the literal original normalized occurrence expansion, replace ONLY the two free rough indicators by U(n)U(v), keeping every other occurrence factor, actual normalized profile, Mellin phase and retained owner rectangle. Let A_delta(x) be the difference of original rough and upper product coefficients at x (complex, signs retained). It is supported on the set B of positive products of retained occurrence tuples with G(n)!=0 or G(v)!=0. The same support/majorant applies to the positive Gap occurrence coefficient, if one wishes to retain the original comparison form. For this support, count all frozen tuples and the two free intervals, ignoring masks only for an upper bound:
  #B <= #gap-support tuples <= M (X epsilon*Y + X*Y epsilon) << N epsilon.
In particular this holds for the union of disjoint retained rectangles, NOT multiplied by their number. No assumption that an actual gap tuple exists.

Every positive x<=C N has at most d12(x) ordered occurrence factorizations for the actual fixed slot pattern (pad unit slots if necessary); tau(n),tau(v)<=tau(x) for n,v|x. Hence
  |A_delta(x)| <= 2 d12(x) tau(x)^2 <= 2 tau(x)^13,
where d12(x)<=tau(x)^11 since the first eleven factors determine the last. Same for the positive gap coefficient. The upper replacement is not rough, so do NOT use rough-supported divisor moments here. Ordinary fixed-power divisor moments suffice; the original tau^j<=d_(2^j) yields sum_{x<=CN}tau(x)^j <<_j N log(N)^(2^j-1), by the elementary ordered-factor count. These exponents can be very large but fixed; epsilon beats every fixed log power.

For the actual signed physical moduli Q with rho(q) norm<=1, q<=N^.5978<=N^.6 and gcd(N,q)=1, use the exact kernel K(q,x)=1_{x=N mod q}-1_{gcd(x,q)=1}/phi(q) (same zero for nonunit multiplier). All original masks retained, since the following is an absolute majorant. For x!=N, #q dividing nonzero |x-N|<=tau(|x-N|). Holder (2,4,4) gives
  sum_{x in B,x!=N} |A_delta(x)| tau(|x-N|)
   <= 2 (#B)^(1/2) (sum_{x<=CN} tau(x)^52)^(1/4)
                        (sum_{x<=CN,x!=N}tau(|x-N|)^4)^(1/4)
   << N epsilon^(1/2) log(N)^J.
Use the original shifted divisor moment with at most two preimages per positive difference, not a shifted-correlation theorem. At x=N, separately bound |A_delta(N)| #Q <=2 tau(N)^13 N^.6 = N^(.6+o(1)), using original divisor subpower. Never evaluate tau(0).
The exact primitive mean contribution is bounded by
  (sum_{x in B}|A_delta(x)|) * sum_{q<=N^.6} 1/phi(q)
   << N epsilon^(1/2) log(N)^J'
via Cauchy, the ordinary tau^26 moment and the original reciprocal-totient bound. It is not approximated by an independent mean. For any fixed A, choose the factorial accuracy B>2(A+max(J,J')+1) before N, then all three terms are O_A(N/log^A N). The original actual h and cutoff are unchanged. Constants uniform over the considered occupied rows and owners with fixed original parameter regime, and the <=13 owners and log^2 mode scalar are absorbed by choosing A two powers larger. No new external input or per-owner hypothesis added to hTail.

Consequently the signed rough physical rectangle error differs from the signed upper polynomial error by O_A(N/log^A N), after original aggregation, without using Fourier completion of the gap at all. The same direct argument pays the complete positive gap error in the original comparison route. This is strictly stronger than the earlier partial high-gcd gap payment, which is now unnecessary for this slice. It is not a proof of upper-polynomial low-gcd cancellation. The old rough owner-strip payment is reused before replacing the indicators on retained rectangles, so no unsupported rough moment is applied to the upper polynomial on omitted strips.

## 3. Exact finite regression actually executed locally

Python 3, Fraction, seed 4318. Actual exit 0:
 PASS 180 synthetic cases; 62801 retained tuples; 21354 gap-support tuples; 5278 nonzero difference coefficients

Reproduction:
```python
from fractions import Fraction as F
from math import gcd, comb, factorial
from random import Random
from collections import defaultdict
r=Random(4318)
def tau(n):return sum(n%d==0 for d in range(1,n+1))
def phi(n):return sum(gcd(a,n)==1 for a in range(1,n+1))
cases=occ=bad=nonzero=0
for _ in range(180):
 N=2*r.randrange(10,65); P=r.choice([(2,3,5),(2,3,5,7),(2,3,5,7,11)]); h=r.choice([0,2,4]); M=r.randrange(2,6); X=r.randrange(3,15); Y=r.randrange(5,25)
 E=sum((F(1,p) for p in P),F(0))**(h+1)/factorial(h+1)
 def parts(n):
  k=sum(n%p==0 for p in P); U=sum((-1)**j*comb(k,j) for j in range(min(k,h)+1)); G=comb(k,h+1) if k>=h+1 else 0; R=int(k==0)
  assert 0<=U-R<=G and 0<=U<=tau(n) and 0<=G<=tau(n)
  return R,U,G
 a={m:F(r.randrange(-3,4),3) for m in range(1,M+1)}; f={n:F(r.randrange(-3,4),3) for n in range(1,X+1)}; g={v:F(r.randrange(-3,4),3) for v in range(1,Y+1)}
 B=defaultdict(F); R0=defaultdict(F); U0=defaultdict(F); S=set(); ct=0
 for m in a:
  for n in f:
   rn,un,gn=parts(n)
   for v in g:
    rv,uv,gv=parts(v); x=m*n*v
    if (x+m+v)%4==0:continue
    w=a[m]*f[n]*g[v]; R0[x]+=w*rn*rv; U0[x]+=w*un*uv
    B[x]+=w*(rn*rv-un*uv); assert abs(rn*rv-un*uv)<=gn*uv+un*gv
    occ+=1
    if gn or gv: S.add(x);ct+=1
 assert len(S)<=ct<=2*M*X*Y*E
 for x in B:
  assert R0[x]-U0[x]==B[x]
  if B[x]:assert x in S and abs(B[x])<=2*tau(x)**4
  nonzero+=B[x]!=0
 Q={q:r.choice([-1,0,1]) for q in range(2,23) if gcd(q,N)==1}; ph={q:phi(q) for q in Q}
 def err(A):return sum((rho*w*(int((x-N)%q==0)-F(int(gcd(x,q)==1),ph[q])) for q,rho in Q.items() for x,w in A.items()),F(0))
 assert err(R0)-err(U0)==err(B)
 bound=sum(abs(w)*(len(Q) if x==N else tau(abs(x-N))) for x,w in B.items())+sum(abs(w) for w in B.values())*sum((F(1,ph[q]) for q in Q),F(0))
 assert abs(err(B))<=bound
 bad+=ct;cases+=1
print('PASS',cases,'synthetic cases;',occ,'retained tuples;',bad,'gap-support tuples;',nonzero,'nonzero difference coefficients')
```
Three-slot synthetic integer support and signed rational profiles; arbitrary fixed owner mask proxy. Not actual Full87 execution, asymptotic certification, numerical certificate coverage, or Lean proof.

## 4. Terminal delta and stopping rule

S1 hUpper | F043 .12 row literal signed two-long band | original full projection consumer, active algebraic remainder candidate | before: upper low-gcd + comparison-gap low-gcd + other residuals | reused original Brun gap factorial bound, exact physical kernel, original divisor moments, owner-strip payment and reciprocal-totient bound | after: whole comparison gap paid mathematically in this scope, no separate low-gcd gap estimate required, only upper polynomial low-gcd signed error remains for this specific local two-long route, other rows and actual F041 still OPEN | new compiled/kernel declarations 0/0, new certified finite coverage 0, new F/S1 formula closures 0, root not closed.

No compiler task launched because prior import-only failures remain unresolved; no new Lean wrapper, no new external inputs, no cache mutations, no A/C/G19 changes. Supporting skill references unavailable in prior reads. Reuse comparison: old gap completion needed real low-gcd cancellation and at least one additional analytic estimate; direct support payment needs only existing factorial/divisor-moment inputs and a future focused consumer verification, cost not measured. Next indispensable mathematical node: attack the upper polynomial's actual low-gcd signed Fourier correlation (or weaker joint direct estimate), not further gap estimates. No claim of paid full F043 or .12 row, no restart of generic switched variance or unapproved twisted Weil.
