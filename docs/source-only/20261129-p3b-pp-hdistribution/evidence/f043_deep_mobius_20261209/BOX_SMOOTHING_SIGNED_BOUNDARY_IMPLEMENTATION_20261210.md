# F043 — exact signed box-average correction on the original discrepancy

Baseline 67ab103687845ba4282e51a286e794fcbb7ea85f; new source f1e1384588685f27dc0ae0d2f14b929a91efa68d, blob 2201f19a7227f907734a873502d6a396e90167ef. S1 b=3/4, frozen S2/F041/F043 unchanged. Source-only/uncompiled; no new external input or expanded row scope.

## Actual consumer and reuse-first choice

Part3TwoLongSmooth.lean (root) defines twoLongProductSignedError S T A Q a alpha rho w as sum_q rho(q) sum_m alpha(m) twoLongProductError(q,a,m,S,T,w). Part3TwoLongBrunComparison.lean blob 578900eb23e4f349ae235c759bd6701d1b6d778e defines the actual progression-minus-primitive-mean kernel and proves private twoLongProductError_eq_sum_kernel. After the original Brun quotient expansion (twoLongProductError_divisorExpansion_eq_sum, twoLongQuotientCarrier_Ioc) and Abel prefixes, take w(n,v)=f(n) independent of last variable v. The short multiplier includes the fixed positive Brun divisor product c, using image m->cm and corresponding original alpha; injective since c>0. No changes to original signed weights, owner, or physical q carrier. Keep the original Abel prefixes before smoothing; do not use the old pointwise-in-q Abel inequality to move a modulus-average bound through a q-dependent supremum. Exact original prefix coefficients are independent of q.

Rather than introducing a new convolution carrier, use the actual E(l,u)=twoLongProductSignedError S (Ioc l u) A Q a alpha rho (fun n _=>f n). The new theorem ImbalancedChen.Part3.twoLongProductSignedError_sub_boxAverage_eq_boundary proves, for L<=U, H>0:
 E(L,U) - (1/H) sum_{0<=h<H} E(L+h,U+h)
 = (1/H) sum_{0<=h<H} [E(L,L+h)-E(U,U+h)].
Uses original kernel, disjoint interval additivity, sum_congr and elementary linearity. No extra premise on coprime moduli or signs, no changed primitive mean. Source candidate has NOT undergone elaboration or independent kernel check. No forbidden proof tokens on readback; not axiom audit. Empty/reversed original prefixes: L=U works; U<L is original empty case and must be handled before applying theorem. H=1 gives zero boundary.

## Exact boundary payment
For fixed h, both endpoint intervals have exactly h integers (including h=0); overlap when h>U-L causes no problem since difference is signed. Thus at most 2 M X h original ordered triples with positive variables; all products cmnv <=N^(1+o(1)) on current scale box, including added endpoint positions. For product x != N, sum over original q satisfying q|(x-N) costs at most tau(|x-N|)=N^o(1); for x=N count at most tau(N)^2 triples for each fixed c, pay N^(.6+o(1)). Mean costs sum_{q<=N^.6}1/phi(q)=N^o(1) per triple. With |alpha|,|f|,|rho|<=1, uniform bound per h is O(N^o(1) M X H+N^(.6+o(1))). The average over h is normalized by H and incurs NO additional H power. The original fixed scale box from e76881f has s_hi=.121,x_hi=.321,H=floor N^.54, so boundary exponent .982 remains below one. Existing Fourier attenuation candidate 197763667aa62147796f6384c564e2b09f47a099 is exactly the coefficient of the same average of translated intervals, by reindex v=n+h and linearity of normalized Fourier coefficient. No second smoothing scheme. No claim of Lean proof of asymptotic payment; this is a direct source derivation and exact boundary identity implementation. Need bind prefix coefficients, primitive mean and high/low reciprocal bounds in actual consumer.

## Executed finite regression (Python3, Fraction, seed4367)
Actual exit0:
PASS 220 signed rational kernels; 1785 shifts; 748 shifts exceeding interval length; 152 empty-interval shifts

```python
from fractions import Fraction as F
from math import gcd
from random import Random
r=Random(4367); cases=shifts=overlap=empty=0
for _ in range(220):
 N=r.randrange(4,300)*2; c=r.randrange(1,5); M=r.randrange(1,6); X=r.randrange(1,8); L=r.randrange(1,12); U=L+r.randrange(0,12); H=r.randrange(1,17)
 Q=[q for q in range(2,24) if gcd(N,q)==1]; rho={q:F(r.randrange(-2,3),2) for q in Q}; alpha={m:F(r.randrange(-3,4),3) for m in range(M+1,2*M+1)}; f={n:F(r.randrange(-3,4),3) for n in range(X+1,2*X+1)}; phi={q:sum(gcd(i,q)==1 for i in range(1,q+1)) for q in Q}
 def E(l,u):
  return sum((rho[q]*am*fn*(int((c*m*n*v-N)%q==0)-F(int(gcd(c*m*n*v,q)==1),phi[q])) for q in Q for m,am in alpha.items() for n,fn in f.items() for v in range(l+1,u+1)),F(0))
 e=E(L,U); sm=F(0); bd=F(0)
 for h in range(H):
  z=E(L+h,U+h); left=E(L,L+h); right=E(U,U+h)
  assert e-z==left-right
  sm+=z;bd+=left-right;shifts+=1;overlap+=h>U-L;empty+=L==U
 assert e-sm/H==bd/H
 cases+=1
print(f'PASS {cases} signed rational kernels; {shifts} shifts; {overlap} shifts exceeding interval length; {empty} empty-interval shifts')
```
Synthetic rational coefficients are a subset of complex coefficients; regression tests exact finite algebra only, not the asymptotic bound or Full87 certification.

Terminal delta: S1 hUpper | F043 locked owner smoothing | actual twoLongProductSignedError and original ownerError_le_active_pool | before exact original box-average correction unimplemented | reuse original discrepancy kernel and interval additivity | after exact endpoint correction source candidate, no new convolution carrier | new kernel acceptance 0, certified finite coverage 0, S1/frozen F closures 0 | F041/F043 OPEN | next verify exact source and existing Fourier candidate when compatible worker/cache healthy; actual physical boundary and primitive mean estimates still need formal binding; implement only necessary reciprocal estimate. No compilation submitted: stop condition from 67ab103 (even small phase import timed out) unchanged, no new worker evidence. Main skill reread; supporting references unavailable as previously recorded. No new external inputs, no A/C/G19 edits, preserve historical candidate and accepted objects.