# F043: actual divisor-switch reduction with paid target and rough cofactor collisions

Baseline dfbc79fb14d0766ef93bb3bcf4a28056d19f2020. Active S1 b=3/4, original F041/F043 and S2 unchanged. A mathematical reduction of the required signed physical error, not a proof of its remaining off-diagonal average and not compiled Lean. No new external input or change to original weights. Work only on the existing full projection consumer of DIRECT_FULL_PROJECTION_20261210.md. Previous clustered payment and nonclustered obstruction retained.

## 1. Actual inputs and exact reindexing

Let L=log N, Q=floor(N^(3/5)), C=max(D,R) from the existing log-half consumer, and Y=ceil(8192 exp(width) N). For a fixed actual Row and owner d, A(x)=actualProductCoefficient d x; its original carrier is contained in [1,Y]. Put z_s=chartRoughness K s.j. The actual original normalized occurrences all carry the same rough mask, so A(x)!=0 implies every prime divisor of x exceeds z_s. As established in ROUGH_CLUSTER_22_PAYMENT_20261210.md, log z_s >= c L/(log L)^3 uniformly in occupied rows at fixed width. Only this support fact is needed here; the expensive improved rough moments are NOT required. Existing actualProductCoefficient_norm_le gives |A(x)|<=tau(x)^12. By elementary d_k counting and tau^e<=d_(2^e), fixed moment orders have fixed logarithmic losses.

Write rho_d(q) for the exact actual owner-restricted coefficient: original attached rho, the highCells minus physicalEligibleCells mask, original short and unit-slot cuts, and C<q<=Q. The small/rough factorization q=a*b and label are unique on the actual support, as proved inside P3BActualTaggedLowConductor.ownerError_le_active_pool. Thus |rho_d(q)|<=1, not a multiplicity over keys. At positive q with gcd(N,q)>1 the full nonprincipal projection is zero; restrict to gcd(N,q)=1 exactly. Alternatively actual small-prime carrier and rough universe are N-coprime. No change to the original projection.

For gcd(N,q)=1 the original centered full kernel is 1_{x=N mod q} - 1_{gcd(x,q)=1}/phi(q), by the existing character orthogonality and product-kernel identities. Let S_d be its signed sum over x,q. Define T_d=sum_{q}rho_d(q)/phi(q), M_d=sum_x A(x), with the same restricted support, not the density for a different policy. (T_d here denotes a signed mean factor, not the beta threshold in the prior projection note.) Exact x=N congruence is A(N)*sum_q rho_d(q), already O(N^.7) from cap Q and fixed divisor subpower. For nonzero congruence write h=(x-N)/q in Z. This is a bijection retaining rho_d(q), A(N+hq), q range and 1<=N+hq<=Y. In particular 0<|h|<=max(Y,N)/(C+1)=O(sqrt N log^(2097177)N) eventually. No replacement of rho_d(q) by an arbitrary coefficient depending only on h or a lower-dimensional label.

## 2. Pay removal of the original mean mask by its exact correction

Use the already proved P3BCoprimeMeanPrimeBudget.prime_divisor_signed_totient_sum_le, with |rho_d|<=1 (real actual rho times indicator) and physical cap Q. For fixed x with A(x)!=0, all p|x exceed z_s. Therefore
    sum_{q:gcd(q,x)>1} |rho_d(q)|/phi(q)
      <= sum_{p|x} 4(1+log(max(1,Q)))/(p-1)
      << L^2/z_s.
There are <= log(Y)/log 2 distinct prime factors. This is the same finite prime-divisor estimate used for F044 but with the original HB rough support; no invocation of the labelled-prime terminal for a composite HB row. The original exact coprime mean equals M_d*T_d minus the exact correction, bounded by (L^2/z_s)*sum_x|A(x)|=O_A(N/L^A) for every fixed A, since sum tau(x)^12 is N times a fixed log power and z_s dominates every log power. The mask is removed ONLY with this paid correction. N-coprime restriction on q, owner cuts and coefficient remain identical in both mean and congruence.

## 3. Pay the two actual switched collisions

(a) Target collision: x=N+hq, h!=0, gcd(N,q)=1 implies gcd(x,q)=1, hence
    gcd(x,|h|)=gcd(x,N).
Likewise for every original occurrence factor n of x, gcd(n,|h|)=gcd(n,N), since gcd(n,q)=1. If A(x)!=0 and gcd(x,N)>1, some prime p|N, p>z_s divides x. The number of such x<=Y is <=sum_{p|N,p>z_s} floor(Y/p)<<N L/z_s. This count is on product x, not an independently filtered alpha and beta coefficient.

(b) Quotient collision: if a prime p>z_s divides both q and h, p^2 divides |x-N|. For x!=N the number of possible products in [1,Y] satisfying this for any such prime is at most
    2*max(N,Y)*sum_{p>z_s}1/p^2 << N/z_s.
Use nonzero multiples, with no +1 per p. The target collision is excluded first and the two slices are disjoint if desired. This applies to all large-prime factors, in particular the actual rough factor b of q=a*b: each p|b is >=w=N^omega(delta), and for fixed delta>0, omega(delta)>0, w>z_s eventually by occupied chart geometry. Thus the retained switched congruence has gcd(b,|h|)=1. No assertion that the SMALL factor a is coprime to h: its small-prime powers must still be handled. No claim of removing a squarefree condition or changing the original modulus policy.

For either exceptional product set B, at each x!=N the total absolute congruence coefficient over original physical moduli dividing |x-N| is <=tau(|x-N|), even with actual owner-specific masks. Using existing |A(x)|<=tau(x)^12 and Holder exponents 4,4,2 gives
    sum_{x in B, x!=N}|A(x)| tau(|x-N|)
      <= (sum_{x<=Y}tau(x)^48)^(1/4)
         (2 sum_{u<=max(N,Y)}tau(u)^4)^(1/4) |B|^(1/2)
      << N L^K / sqrt(z_s)
      = O_A(N/L^A).
K is a huge FIXED constant. No numerical divisor table and no assumption of roughness for |x-N|. The factor two counts the two signs of the difference. Exact product x=N was paid separately in section 1. This argument pays the actual restricted sums and not just a count of pairs.

## 4. New precise remaining switched estimate

With h in the above nonzero signed range, let G_d consist of exact original q and x=N+hq in carrier, with gcd(x,N)=1 and no common prime p>z_s of q and h. We have shown
    S_d =
      sum_{(h,q) in G_d} rho_d(q) A(N+hq)
        - M_d*T_d
      + O_A(N/L^A),
uniformly for the original owner and row at fixed width and delta. Here S_d is the original full centered physical owner error; M_d and T_d retain the original unmasked mass and original coefficient factor as explicitly defined. Importantly the MAIN mass is not restricted by the new h masks; no automatic cancellation of its signed harmonic factor is claimed. Aggregate at most 13 owners and |modeScalar|<=36 L^2. The remaining required estimate is O(N/L^19) per owner as a sufficient condition, or the original weaker joint owner/mode estimate O(N/L^17); do not promote the sufficient per-owner bound to a new mandatory premise.

If one expands A into alpha(n)beta(m), all retained terms satisfy gcd(n,h)=gcd(m,h)=1. Hence the equation n*m=N+hq gives the exact primitive class q≡-N*h^{-1} mod n and m≡N*n^{-1} mod |h|. The original alpha and beta SW licences apply to their own low-modulus sums; neither is a licence for the q-dependent joint weight rho_d(q)*beta((N+hq)/n). Even when |h| is below the subhalf threshold, this dependence and the original owner/cell mask survive. The sign h<0 merely changes the integer progression; all gcds use |h|. The rough b part is also coprime to h, so CRT can be applied without the high-prime collision case. The remaining small-factor gcd cannot be silently dropped. This is a genuine simplification of the actual switched arithmetic problem; it does not establish the off-diagonal estimate or prove all remaining q are Medium-admissible. No new F041 assumption, no replacement of policy or density.

## 5. Actual finite regression

Executed local Python with Fraction, exact gcd and totient, arbitrary signed synthetic modulus/rough product coefficients. Exit 0:
    PASS 120 exact signed switch and mean identities; 4048 nonzero-shift terms; 299 target collisions; 362 large-prime quotient collisions

Reproduction:
```python
from fractions import Fraction as F
from random import Random
from math import gcd
from sympy import factorint,totient
r=Random(4315); count=badtarget=badcollision=0
for _ in range(120):
    N=2*r.randrange(10,90); Y=2*N; C=r.randrange(2,10)
    Q=r.randrange(C+1,30); z=r.randrange(2,6)
    A={x:F(r.randrange(-3,4),5) for x in range(1,Y+1)
       if all(p>z for p in factorint(x))}
    rho={q:r.randrange(-1,2) for q in range(C+1,Q+1) if gcd(N,q)==1}
    congr=sum((A[x]*v for q,v in rho.items() for x in A if (x-N)%q==0),F(0))
    exact=A.get(N,0)*sum(rho.values()); B1=B2=good=F(0)
    for q,v in rho.items():
        for h in range((1-N+q-1)//q,(Y-N)//q+1):
            x=N+h*q
            if h==0 or x not in A: continue
            assert gcd(x,h)==gcd(x,N)
            if gcd(x,N)>1:
                assert any(p>z and N%p==0 for p in factorint(x))
                B1+=v*A[x]; badtarget+=1
            elif any(p>z for p in factorint(gcd(q,abs(h)))):
                assert any(p>z and (x-N)%(p*p)==0 for p in factorint(gcd(q,abs(h))))
                B2+=v*A[x]; badcollision+=1
            else: good+=v*A[x]
            count+=1
    assert congr==exact+B1+B2+good
    mean=sum((v*A[x]/int(totient(q)) for q,v in rho.items()
              for x in A if gcd(q,x)==1),F(0))
    total=sum(A.values())*sum((F(v,int(totient(q))) for q,v in rho.items()),F(0))
    corr=sum((v*A[x]/int(totient(q)) for q,v in rho.items()
              for x in A if gcd(q,x)>1),F(0))
    assert mean==total-corr
print('PASS 120 exact signed switch and mean identities;',count,'nonzero-shift terms;',
      badtarget,'target collisions;',badcollision,'large-prime quotient collisions')
```
These tests verify only exact finite algebra and the collision implications, not asymptotic savings, historical-policy coverage, or kernel acceptance.

## 6. Terminal delta and stop condition

New mathematically paid error types: target collision, large-prime quotient collision, HB coprime mean correction (reuse of existing F044 finite supplier). New exact signed switched correlation form 1. No new bound for that correlation. New accepted Lean declarations 0, new certified finite numerical coverage 0, F closures 0, S1 closure 0. P1 session terminated, Slava SSE HTTP 429; no local lean executable. No new candidate Lean file or rebuild. Main skill read; supporting references previously unavailable. Do not repeat paid collision/mean work or build generic CRT/CRT-collision libraries. Next investigate genuine same-family bilinear correlation in the primitive class q≡-N/h mod n, with actual q weight and dependent beta intact; stop this approach if only the unweighted progression estimate is available, and retain the real F043 gap. Original F041 applicability and matching density remain open.
