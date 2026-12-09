# F043 — dyadic switched off-diagonal: large common divisors and short shifts paid

Baseline beb124ecadd5371df5c765d402d4ddc4325b07df. S1 b=3/4; original F041/F043 and historical S2 unchanged. Mathematical estimate, not Lean acceptance. Same actual consumer and original coefficient as SWITCHED_NH_DIAGONAL_20261210.md. This round attacks part of the off-diagonal itself; no new spectral assumption, change of sieve policy, or new mandatory per-owner premise.

## 1. Localize the existing Cauchy multiplier

For fixed actual row and owner d, partition the original positive moduli C<q<=Q into dyadic bands [M,2M), M a power of 2. Keep the exact original rho_d(q) and cuts, including gcd(N,q)=1. There are O(log N) bands. Let Y=ceil(8192 exp(width) N), H_M=floor(Y/M), h in the signed nonzero interval [-H_M,H_M]. Since x=N+hq is in [1,Y], this interval contains all retained tuples. Restrict n to the original alpha carrier with alpha(n)!=0, an exact deletion in the linear expression before applying Cauchy. No beta carrier changes. In each band put
    X_M(n,h)=sum_q w(n,h,q),
where w is the previous actual switched weight restricted to this band (zero for excluded tuples). Define T_M=sum_q rho_d(q)/phi(q) in this band and mu_M=M_beta*T_M/(2H_M), with M_beta the original unmasked beta mass. H_M>=1 for nonempty bands at sufficiently large N. As in the previous note, the exact-product deletion and paid mean/target/quotient collision errors apply to this band individually by their absolute majorants. Their sum across bands remains affordable.

The per-band centered variance V_M=sum_{n,h}|X_M-mu_M|^2 has Cauchy multiplier K_M=2H_M sum_n |alpha(n)|^2 << U*N/M, since |alpha|<=1 and n lies in [U,2U], U>=1. The exact physical mode is the sum of the band linear expressions plus the paid errors. Triangle over bands is a sufficient route with one log loss, not a requirement to prove independent band estimates if the original joint estimate is cheaper. Do NOT replace the global multiplier with this smaller one without actually partitioning the linear expression and its mean first.

The previous diagonal D_M<<N log^B N still holds by restriction of a nonnegative pool. Since M>C/2, C>=floor(sqrt N/log^2097177 N), U<<N^(1/3+1/2000), its Cauchy payment is still O_A(N/log^A N), uniformly in M. This is reuse, not a new proof credit.

## 2. Actual off-diagonal shifts and symmetric exceptional pair set

For a nonzero ordered pair of weights in the same (n,h) fibre, q!=q', we have q'=q+n*j, m'=m+h*j with j a nonzero signed integer; gcd(n,|h|)=1 by the already paid target collision. Also gcd(n,q)=1, gcd(m,|h|)=1 since x=nm=N+hq is coprime to both q and h (gcd(N,q)=1 and gcd(x,N)=1). Hence
    gcd(q,q')=gcd(q,|j|), gcd(m,m')=gcd(m,|j|).
This is exact, including negative h,j. Choose Z=z_s=chartRoughness K s.j (real, >=2 eventually). The original common rough support has log Z >= c log N/(log log N)^3, and every prime dividing a nonzero occurrence product exceeds Z. For fixed positive omega(delta), the rough modulus prime cutoff w=N^omega eventually exceeds Z.

Define the exceptional off-diagonal pair set E_M by the union of:
    gcd(q,q')>Z;
    gcd(m,m')>Z;
    gcd(n,|j|)>Z;
    0<|j|<=M/(U Z).
All predicates are symmetric under exchanging q and q', m and m' (j goes to -j). The use of gcd> Z rather than a specific shared prime also covers large composite gcd. The set is an exact partition of the existing off-diagonal, not a restriction of the original theorem. All previous owner/cell/physical/coprime/collision masks remain in w.

## 3. Pay the actual exceptional pair sum

Fix a nonzero first tuple (n,h,q), with m=(N+hq)/n. Since both q,q' lie in [M,2M), every allowed j satisfies 0<|j|<M/n<=M/U. For each positive integer g>Z, the number of possible nonzero j divisible by g in this range is at most 2 floor(M/(Ug))<=2M/(UZ). There is NO +1 per g, because j=0 is excluded. If gcd(q,q')>Z then some divisor g>Z of q divides j. If gcd(m,m')>Z then some divisor g>Z of m divides j, and likewise for n. For the short-shift predicate the same bound follows by integer counting directly. Union bound gives
    degree_E(n,h,q) <= (2M/(UZ))*(1+tau(q)+tau(m)+tau(n)).
Here degree counts all possible second tuples satisfying the symmetric exceptional mask, regardless of whether their weights vanish. This is uniform in the actual first tuple and uses no prime distribution of rho.

Apply 2|w w'|<=|w|^2+|w'|^2 and symmetry of E_M. Then
    |sum_{E_M} w(n,h,q) conj(w(n,h,q'))|
      <= sum_{n,h,q} |w(n,h,q)|^2 degree_E(n,h,q).
For x=nm=N+hq, x!=N, n,m divide x and q divides |x-N|. There are at most tau(x)*tau(|x-N|) first tuples at fixed x; h is fixed by x,q and m by x,n. By the actual beta norm bound |beta(m)|<=tau(m)^11 and |rho_d(q)|<=1, the right side is
    <= (8M/(UZ)) sum_{1<=x<=Y,x!=N} tau(x)^24 tau(|x-N|)^2
    << (M/U) * N log^B N / Z.
Indeed for a=tau(x)>=1,b=tau(|x-N|)>=1 the factor 1+tau(q)+tau(m)+tau(n)<=1+b+2a<=4ab. The fixed moment bound uses only original tau^e<=d_(2^e), the elementary ordered-factor counting bound, and Cauchy-Schwarz on the unshifted and nonzero shifted products (at most two preimages per positive difference). No assumption that x-N is rough. All constants are fixed, not numerical tables.

Therefore with the localized Cauchy multiplier,
    K_M * |sum_{E_M} w conj(w')| << N^2 log^B' N / Z,
    sqrt(K_M * |sum_{E_M} w conj(w')|) = O_A(N/log^A N)
for every fixed A. This is a new bound on an exact portion of the real off-diagonal square, not a count alone. It is uniform in M, row and owner (fixed original width, delta etc.). Choose A sufficiently large before the O(log N) band sum, <=13 owners and original mode scalar <=36 log^2 N. No claim that this slice contains a particular nonzero Full87 pair; the estimate holds for the actual slice even if it is empty.

## 4. Precise surviving correlation

Retain the exact mean and cross terms:
    V_M = D_M + E_M_signed + R_M_good,
    R_M_good = sum_{ordered good pairs} w conj(w') - 2 Re(conj(mu_M) sum X_M) + |I|*2H_M*|mu_M|^2.
All three terms are real (pair symmetry); R_M_good need not be nonnegative. From nonnegativity of V_M and the triangle inequality for square roots,
    sqrt(K_M V_M) <= sqrt(K_M D_M) + sqrt(K_M |E_M_signed|)
                     + sqrt(K_M max(0,R_M_good)).
The first two are paid. No mean term is discarded or assigned to the exceptional set. The remaining sufficient target is sqrt(K_M max(0,R_M_good))=O(N/log^20 N) per band/owner, so O(log N) bands and log^2 scalar reach N/log^17 N. Retain the weaker original joint mode target if cheaper.

On every surviving nonzero pair:
    |j|>M/(UZ), gcd(q,q')<=Z;
    gcd(m,m')=1, gcd(n,|j|)=1;
    gcd(b,b')=1 for original rough factors q=a*b, q'=a'*b'.
The middle two equalities use original rough support of all nonzero selected and complementary occurrence factors: any nontrivial divisor has a prime >Z. The last uses w>Z, so any common prime of b,b' would contradict gcd(q,q')<=Z. In addition gcd(b,|h|)=gcd(b',|h|)=1 from the preceding collision payment. The shared SMALL factors of the physical moduli and cross gcds such as gcd(q,m') are not necessarily one. Do not silently impose them. The real double-shift weight remains rho_d(q)rho_d(q+n*j) beta(m)conj(beta(m+h*j)), with both original masks and the exact mean/cross terms. No new bound for the surviving centered correlation is claimed.

This is a legitimate preparation for a coprime CRT/spectral treatment of the remaining term, not a proof that F041's original three-factor NumericGates now apply. The known nonclustered support obstruction is unchanged. The next node must treat the genuinely different arithmetic correlation, not prove the old diagonal again or expand unrelated CRT libraries. Stop if only a positive unweighted estimate is available.

## 5. Actual exact finite regression

Executed local Python 3 using Fraction, random seed 4317. Actual exit 0:
    PASS 400 cases; 3520 ordered pairs; 1186 paid pairs
The test uses synthetic signed real weights, verifies the exact gcd identities, degree bound and symmetric weighted exceptional-pair estimate. It is not a test of actual Full87 retention, a numerical certificate, or Lean acceptance.

```python
from fractions import Fraction as F
from random import Random
from math import gcd
from collections import defaultdict
r=Random(4317); cases=paircount=badcount=0
for _ in range(400):
 N=2*r.randrange(40,250); U=r.randrange(2,12); M=r.randrange(12,65); Y=2*N; Z=r.randrange(2,8)
 I=list(range(U,2*U+1)); rows=defaultdict(list)
 for n in I:
  for q in range(M,2*M):
   if gcd(q,N)!=1: continue
   for h in range(-Y//M,Y//M+1):
    if h==0 or gcd(n,abs(h))!=1: continue
    x=N+h*q
    if not 1<=x<=Y or x%n or gcd(x,N)!=1: continue
    m=x//n
    if r.randrange(3)==0: continue
    w=F(r.randrange(-5,6),7)
    if w: rows[n,h].append((q,m,w))
 bad=F(0); major=F(0)
 for (n,h), row in rows.items():
  for q,m,w in row:
   degree=0
   for qq,mm,ww in row:
    if q==qq: continue
    assert (qq-q)%n==0
    j=(qq-q)//n
    assert mm-m==h*j
    assert gcd(q,qq)==gcd(q,abs(j))
    assert gcd(m,mm)==gcd(m,abs(j))
    paircount+=1
    if gcd(q,qq)>Z or gcd(m,mm)>Z or gcd(n,abs(j))>Z or abs(j)*U*Z<=M:
     degree+=1;bad+=w*ww;badcount+=1
   tau=lambda a:sum(a%d==0 for d in range(1,a+1))
   bound=F(2*M,U*Z)*(1+tau(q)+tau(m)+tau(n))
   assert degree<=bound
   major+=w*w*bound
 assert abs(bad)<=major
 cases+=1
print('PASS',cases,'cases;',paircount,'ordered pairs;',badcount,'paid pairs')
```

## 6. Terminal delta

One new mathematical off-diagonal slice bound (four symmetric predicates in one estimate), one localized sufficient variance target. New bound for surviving centered good correlation: 0. New accepted Lean declarations 0; new certified numerical coverage 0; F closures 0; S1 root closure 0. Slava SSE HTTP 429, P1 session terminated. Main skill read, references previously unavailable. No new candidate Lean file, no cache rebuild, no G19, no new external input. Existing original F041 same-family applicability, F043 real signed correlation and matching density remain OPEN.
