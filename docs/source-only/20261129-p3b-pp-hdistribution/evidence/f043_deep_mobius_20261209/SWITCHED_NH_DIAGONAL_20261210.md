# F043: switched (n,h) dispersion, diagonal payment and exact centered off-diagonal criterion

Baseline 91cdaed4762cbdc2089e8022bb6a87f83d249f7b. S1 b=3/4, original F041/F043, historical S2 unchanged. Mathematical partial result, NOT compiled Lean or full signed correlation bound. Work on the same original full projection after DIRECT_FULL_PROJECTION_20261210.md and SWITCH_COPRIME_COLLISION_PAYMENT_20261210.md; all old candidates and accepted evidence retained. No new external input, policy, or mandatory per-owner hypothesis.

## 1. Group the actual switched correlation, not a surrogate independent coefficient

Fix delta and width as in the existing log-half consumer. Fix an actual row and owner d. Let I=d.alphaCarrier, J=d.betaCarrier, with the original alpha and beta. Let rho_d be the exact real owner-restricted attached coefficient, including all original cuts and the unchanged physical interval C<q<=Q=floor(N^(3/5)), and restrict gcd(N,q)=1 as in the preceding reduction. It is independent of n,m,h once this owner is fixed, and |rho_d|<=1 by the original label and small/rough factor uniqueness. Let Y=ceil(8192 exp(width) N), H=floor(max(Y,N)/(C+1)), Hbank={h in Z:0<|h|<=H}, and K_h=2H. Eventually H>=1. The actual nonzero product lies in [1,Y]. No need for the quotient to be positive. All of the preceding paid collision deletions are kept.

For n in I and h in Hbank let
    X(n,h) = sum_{q} rho_d(q) beta((N+h*q)/n) * 1_{n | N+h*q} * 1_{(N+h*q)/n in J} * 1_{G_d(n*m,h,q)}.
Here terms are interpreted only for integer positive m in J; G_d is exactly the retained collision/product mask of the prior note: x=n*m, 1<=x<=Y, gcd(x,N)=1, no common prime >z_s of q and |h|. Define M_beta=sum_{m in J} beta(m), T=sum_q rho_d(q)/phi(q), and mu=M_beta*T/K_h (complex, T real). The original owner signed centered error is
    S_d = sum_{n in I,h in Hbank} alpha(n)(X(n,h)-mu) + O_A(N/log^A N)
for each fixed A, by the exact switching, exact-product deletion and paid coprime-mean correction already derived. In particular the subtracted mean uses the original M_beta, original T, and no G_d-dependent filtering of the mean. This uniform allocation of the original mean across h is only a proof choice, not a new approximation to the actual count. No replacement of beta or rho by independent stochastic variables.

Apply Cauchy-Schwarz with multiplier
    K_d=K_h * sum_{n in I}|alpha(n)|^2.
Then the squared norm of the displayed main sum is <=K_d * V_d,
    V_d=sum_{n,h}|X(n,h)-mu|^2.
Write w(n,h,q) for the exact summand of X, zero on deleted tuples. Expanding the square gives the exact real identity
    V_d = D_d + O_d - 2 Re(conj(mu) Z_d) + |I| K_h |mu|^2,
    D_d = sum_{n,h,q}|w(n,h,q)|^2,
    O_d = sum_{n,h,q!=q'} w(n,h,q) conj(w(n,h,q')),
    Z_d = sum_{n,h} X(n,h).
O_d is real because both orders of each pair are included (or take Re explicitly). The correction
    R_d = O_d - 2 Re(conj(mu) Z_d) + |I| K_h |mu|^2
is the centered off-diagonal remainder; it is not known nonnegative. This is a new switched variance, distinct from the original physical M001 dispersion variance in P3BM001ActualCauchyDispersion. Do not identify their spectral inputs.

## 2. Pay the entire literal q=q' diagonal

For each surviving tuple (n,h,q), x=N+h*q=n*m is positive, x!=N, and <=Y. For fixed x there are at most tau(x) choices of n (then m=x/n is unique) and at most tau(|x-N|) choices of positive q (then signed h is unique). Thus by |rho_d|<=1 and the existing actual beta norm <=tau(m)^11,
    D_d <= sum_{1<=x<=Y,x!=N} tau(x)^23 tau(|x-N|).
This retains all actual masks; the inequality only enlarges a nonnegative diagonal pool. The exact product x=N was already paid separately. By Cauchy-Schwarz, tau^e<=d_(2^e) and elementary fixed-order divisor moments from the original manuscript,
    D_d << N log^B N
for a fixed B (for instance B=(2^46-1 + 2^2-1)/2). The shifted moment uses at most two preimages per positive difference and endpoint max(Y,N). No roughness of |x-N| is assumed. The earlier improved rough moments can reduce constants, but are not necessary here and are not new obligations.

From exists_actual_medium_family_nonmodulus_licences and ownerAtom_in_family (original zeta<=1/1000),
    U <= d.scale^(1/3+zeta/2) << N^(1/3+1/2000).
The positive selected carrier lies in [U,2U], so |I|<=2U+1 and |alpha|<=1. Since C>=floor(sqrt N/log^(2097177) N),
    K_h <= 2 max(Y,N)/(C+1) << N^(1/2) log^(2097177) N.
Consequently
    K_d << N^(5/6+1/2000) log^(2097177) N,
    sqrt(K_d D_d) << N^(11/12+1/4000) log^B' N.
The exponent is 0.916916666..., strictly below 1. For every fixed A this is O_A(N/log^A N), uniformly in original actual row and owner. In particular the literal diagonal of the new switched variance, after multiplication by the original mode scalar and aggregation of <=13 owners, is fully affordable. This is a genuine new mathematical diagonal bound for the *switched* correlation, not another proof of the previously paid original product diagonal x=N.

Since V_d>=0 and R_d need not be nonnegative,
    sqrt(K_d V_d) <= sqrt(K_d D_d) + sqrt(K_d max(0,R_d)).
The remaining sufficient per-owner target is therefore
    K_d max(0,R_d) << N^2/log^38 N.
If K_d=0 the owner contribution is zero; no division by K_d is required. A joint signed owner estimate at the original mode root remains allowed and may be strictly cheaper; do not turn the sufficient individual variance target into a mandatory stronger statement. This is only a sufficient estimate, not an equivalence to F043.

## 3. Genuine off-diagonal structure and why F041 does not yet supply it

For nonzero weights w(n,h,q), w(n,h,q') with q!=q', the two switched equations give
    n(m'-m)=h(q'-q).
Previous target-collision payment implies gcd(n,|h|)=1. Thus q'-q=n*j, m'-m=h*j for a nonzero signed integer j. Original beta carrier and physical interval restrict both shifted variables. The exact off-diagonal terms are
    rho_d(q) rho_d(q+n*j) beta(m) conj(beta(m+h*j))
with the original two retained masks and n*m=N+h*q. There is no factorization into two independent one-variable sums merely because gcd(n,h)=1. The two cross and mean terms in R_d must also be kept. Dropping one of the two owner/cell masks or replacing either weight by 1 does not give the required cancellation.

Reviewed P3BM001ActualCauchyDispersion, P3BM001ActualDispersionAssembly and P3BM001ActualMediumClassicalSpectralReturn at baseline. The original fixed-cutoff E1/E2 return requires MediumAdmissible with the original three-factor gates and exact Lambda. The switched two-shift expression above has no proved translation to that original Lambda/actual spectral test. Moreover the retained nonclustered fallback witness above 0.5977 cannot satisfy the original uniform Medium ceiling 153/256. No new spectral axiom or unlicensed use of the classical inputs is made. No claim that the diagonal estimate forces the off-diagonal remainder to be small.

The next nonredundant node is a true bound for R_d using the two shifted actual weights, or a weaker sufficient joint-owner direct estimate. In particular a proof of the q=q' diagonal or another unconstrained positive large-sieve estimate cannot substitute for this. Stop the (n,h) Cauchy route if the only available off-diagonal estimate loses the signed correlation or fails the exponent budget; do not develop generic shifted-correlation modules.

## 4. Exact finite regression (executed this turn)

Local Python 3 Fraction + sympy totient; 120 random finite real signed synthetic cases, exact arithmetic. Output: 120 271 10 (cases, nonzero-shift summands including zero coefficients on valid tuples, ordered q!=q' pairs). All exact variance and Cauchy assertions passed. The synthetic mask uses gcd(q,|h|)=1, a special stronger version of the retained large-prime mask, only for checking algebra that is valid for arbitrary masks. No actual Full87 policy or asymptotic estimate is certified. Real-valued samples are not a test of all complex phases; the complex identity follows algebraically.

```python
from fractions import Fraction as F
from random import Random
from math import gcd
from sympy import totient
rng=Random(4316)
tr=diag=off=0
for _ in range(120):
    N=2*rng.randrange(15,75); Q=rng.randrange(8,23); C=rng.randrange(2,6)
    U=rng.randrange(2,9); V=rng.randrange(3,15); H=2*N//(C+1)+1
    I=range(U+1,2*U+1); J=range(V+1,2*V+1)
    hs=[h for h in range(-H,H+1) if h]
    a={n:F(rng.randrange(-3,4),5) for n in I}
    b={m:F(rng.randrange(-3,4),7) for m in J}
    rho={q:rng.randrange(-1,2) for q in range(C+1,Q+1) if gcd(q,N)==1}
    M=sum(b.values(),F(0)); T=sum((F(v,int(totient(q))) for q,v in rho.items()),F(0))
    mu=M*T/len(hs)
    D=O=Z=Var=S=F(0)
    for n in I:
        for h in hs:
            terms=[v*b[m] for q,v in rho.items() if (N+h*q)%n==0
                   and (m:=(N+h*q)//n) in b and gcd(n*m,N)==1
                   and gcd(q,abs(h))==1]
            X=sum(terms,F(0)); d=sum((t*t for t in terms),F(0))
            D+=d; O+=X*X-d; Z+=X; Var+=(X-mu)**2
            S+=a[n]*(X-mu); diag+=len(terms); off+=len(terms)*(len(terms)-1)
    assert Var==D+O-2*mu*Z+len(I)*len(hs)*mu**2
    assert S*S<=len(hs)*sum((v*v for v in a.values()),F(0))*Var
    tr+=1
print(tr,diag,off)
```

## 5. Terminal delta

New switched-diagonal mathematical estimate 1, exact centered off-diagonal criterion 1, newly proved bound for R_d 0, new accepted Lean declarations 0, new certified numerical coverage 0, F closures 0, S1 closure 0. Slava SSE HTTP 429, P1 session terminated. Main skill read; supporting references unavailable in preceding turns. No new uncompiled helper modules, no root changes or cache builds. All earlier results preserved. F041 same-family applicability, F043 actual signed off-diagonal estimate, and matching density remain OPEN. No scope expansion.
