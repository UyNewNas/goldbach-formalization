# F043 — pay local rough reference mass, remove artificial centering, exact determinant CRT

Baseline d658bd7523e02bd78e4a0635e00ad222122fd950. Active S1 b=3/4, frozen F041/F043 and S2 unchanged. Mathematical reduction and reference-component estimate, not Lean acceptance or a bound for the surviving signed correlation. Same actual full projection, owner/cell/physical cuts and signed rho as the previous notes. No change to the original beta in the target: split it by linearity and pay the reference component using an existing original-manuscript supplier. No new external input, no numerical certificate table, no policy adjustment.

## 1. Reuse the existing one-long theorem for a reference on the same carrier

Read actual P3BActualSingletonOneLong.eventually_modulated_oneLong (private, accessible using the existing open-private pattern) and oneLongKernel/oneLongKernel_prefix. Its hypotheses concern arbitrary short alpha, signed rho and a long interval with an arbitrary profile f; it does not require that the long variable be one of the original HB occurrences. Keep the actual owner atom d and exact actual owner-restricted rho_d. From Row.ownerAtom_in_family and exists_actual_medium_family_nonmodulus_licences:
    U<=const N^(1/3+1/2000),  UV<=const N,
    V>=N^c (some fixed c>0 eventually),
    |alpha(n)|<=1,  |beta(m)|<=tau(m)^11.
The lower bound follows from N<=scale^(1+kap) and V=scale/U with U<=scale^(1/3+zeta/2). The original owner scale V is a positive integer lower(C_owner). By attachMediumOwner_betaCarrier and ownedCoefficient, betaCarrier is [V,2V] and beta(V)=0 for V>1, so use (V,2V] (eventual V>1). Keep the same alpha carrier. For the reference choose exactly the original rough cutoff Z=chartRoughness K s.j, z=floor Z, P=primesUpTo z. The occupied chart bounds give v=2^(6K+2)*chartXplus s.j between fixed positive powers of N and const*N. Thus 1<=z<=N^(2/(log log N)^3) eventually, and log Z>=c' log N/(log log N)^3. This is the SAME mask already used in the original HB tuple. The full product of either reference or original beta with alpha remains in [1,ceil(8192 exp(width) N)] by the actual owner scale and carrier upper bounds, without imposing new group-product conditions.

Use any fixed integer J0>=0, set k=max(1,floor(log N)^J0), and partition the integer interval (V,2V] into k consecutive intervals B_i of lengths differing by at most 1. For sufficiently large N, k<=V/2, each length >=V/(2k), and max length <=2V/k. Set r_Z(m)=1_{P^-(m)>Z}. On B_i define
    R_i=sum_{m in B_i} r_Z(m), c_i=(sum_{m in B_i} beta(m))/R_i,
    beta_ref(m)=c_i*r_Z(m), beta_0(m)=beta(m)-beta_ref(m).
No added support outside the actual owner interval. To justify R_i>0 uniformly, use the original appendix Brun-order, Brun-gap and exact one-variable progression sums with modulus 1. The lower polynomial gives
    R_i >= |B_i|*(prod_{p<=z}(1-1/p)-epsilon_N) - O(y),
where y=z^(2 floor((log log N)^2)+1)=N^o(1), and epsilon_N decays faster than any fixed log power. Each divisor's interval count differs from its length divided by the divisor by at most 1. Original prime harmonic upper bound implies the Euler product >=c/log^B0 N for some fixed B0 (expand log(1-1/p), bounded quadratic tail); no new prime distribution theorem is needed. Since |B_i|>=V/(2k)>=N^c/(2k), both errors are absorbed. Hence R_i>>|B_i|/log^B0 N. The constants depend on fixed J0, width and original parameters, not on N, row, owner or i.
Original elementary divisor moments give sum_{m<=2V}|beta(m)|<<V log^B1 N. Therefore max_i|c_i|<<log^(B0+B1+J0) N. The profile f(m)=c_i on B_i has intervalVariation on (V,2V] bounded by max|c_i|+2 sum_i|c_i|=log^O(1) N (endpoint convention of weighted_Ioc_prefix_bound). For J0=0 this is a single constant. No need to generate a table of intervals; the finite partition is defined symbolically.

Apply eventually_modulated_oneLong with S=actual alpha carrier, short coefficient=actual alpha, Q=actual owner-restricted physical moduli (or one original band), rho=rho_d, P as above, L=V, H=2V, z=floor Z, theta=19/20. The positive coprime moduli and |rho|<=1 are from the exact original owner-reindexing. The two required budgets hold:
    (sum_S|alpha|)(sum_Q|rho|)<<U*N^.6<<N^.95,
    (sum_S|alpha|)*2V*(sum_Q |rho|/phi(q))<<UV*(1+log N)^2<<N log^2 N.
For the first, 1/3+1/2000+3/5<19/20 strictly. For the second use the existing elementary reciprocal totient sum (even the coarse tau/q majorant suffices). Constants for the second are uniform at fixed width and original geometry. Choose local logarithmic accuracy before N to absorb intervalVariation and later mode/band losses. By literal oneLongKernel definition, commutativity n*m=m*n, and finite sum exchange, its left-hand side equals EXACTLY the same original signed centered owner discrepancy with beta replaced by beta_ref. Both the congruence and exact coprime mean retain the same rho and masks. Therefore for every fixed A:
    S_d(beta_ref)=O_A(N/log^A N).
This is not an application of the more restrictive wideOneBrun predicate on the original row: it is a valid application of the already existing arbitrary-coefficient one-long theorem to the reference. The true beta is decomposed, not replaced in the theorem. Linearity gives S_d(beta)=S_d(beta_0)+O_A(N/log^A N). There is no division by the original signed beta mass (it may vanish).

## 2. Exact zero mass and optional small additive frequencies

Every block has sum beta_0=0, hence also sum_J beta_0=0. Both beta_ref and beta_0 are rough; the latter obeys |beta_0(m)|<<log^B N*tau(m)^11 and sum|beta_0|<=2 sum|beta| (because each reference block has L1 mass equal to the absolute value of its original block sum). These are the same kinds of bounds as the previous actual beta proofs, with a fixed logarithmic loss only. The reference is not claimed to be an HB convolution or to meet the original MediumAtom numeric gates. Do not use the original twelve-factor pointwise bound for beta_0 without a separate justification.

For any real xi (e(t)=exp(2*pi*i*t)), subtract e(xi*m_i) for any m_i in B_i:
    |sum_m beta_0(m)e(xi*m)|
       <= 2*pi*|xi|*(2V/k)*sum_m|beta_0(m)|.
Thus for any fixed F,A, choose J0>F+A+B1+2 and obtain O_A(V/log^A N) uniformly on |xi|<=log^F N/V. This is only a LINEAR beta_0 Fourier estimate. It does not imply a shifted product estimate or cancellation of arbitrary frequencies modulo a moving large modulus. J0=0 is sufficient for the zero-mean reduction below; use larger J0 only if the genuine correlation consumer benefits. No bulk numerical work.

## 3. Remove the artificial mean in the switched variance

Apply the already derived mean-mask, exact-product, target and quotient-collision payments to beta_0. Those proofs use only rough support, positive carrier, fixed divisor-moment bound and alpha/rho bounds, so the added fixed log power is absorbed in the same estimates. In particular the exact coprime mean of beta_0 is NOT literally zero, but its unmasked mean is zero and the previously proved F044-based correction gives O_A(N/log^A N). The previous x=N, target and large quotient collision estimates remain valid. The earlier clustered slice payment may be retained on the original beta before the reference decomposition; no need to prove it again for beta_0.

For each actual dyadic q-band [M,2M), form X_0(n,h)=sum_q w_0(n,h,q) using beta_0 in the exact same switched kernel and all prior retained masks. Then
    S_d(beta)=sum_bands sum_{n,h} alpha(n) X_0(n,h) + O_A(N/log^A N).
There is no constant mu_M to distribute over the h interval, and no mean cross term or squared mean. The localized Cauchy multiplier K_M<<UN/M stays unchanged. The variance is now literally
    sum|X_0|^2 = D_0 + E_0 + G_0,
where D_0 is the previous diagonal, E_0 is the previous symmetric exceptional off-diagonal pair set (four predicates), and G_0 is the surviving signed off-diagonal sum. The previous estimates for D_0,E_0 apply with the additional fixed logarithmic factor because their counting proofs used beta divisor majorants and roughness only. They still pay arbitrary log accuracy after multiplication by K_M. G_0 is real by exchange symmetry, not necessarily nonnegative. The remaining sufficient target is
    sqrt(K_M max(0,G_0)) << N/log^20 N
per original band/owner, with at most O(log N) bands, 13 owners, and modeScalar<=36 log^2 N. Original weaker joint mode target is still allowed. This is a simpler sufficient condition, not a new necessary premise or a proof of the surviving bound.

## 4. Exact determinant and primitive CRT on the surviving pairs

For q!=q', original nm=N+hq, nm'=N+hq', q'-q=n*j, m'-m=h*j. Direct subtraction yields
    q'*m-q*m'=N*j.
Let g=gcd(q,q'), a=q/g, b=q'/g, k=j/g. Since gcd(n,q)=1, gcd(q,q')=gcd(q,|j|), so g divides j. Then gcd(a,b)=1 and gcd(k,ab)=1, since b-a=n*k and gcd(a,b)=1. Also gcd(N,ab)=1. Thus the exact primitive determinant relation is
    b*m-a*m'=N*k,
    m == N*k*inverse(b) (mod a),
    m' == -N*k*inverse(a) (mod b).
These formulas hold with signed k and negative h, including unit moduli (trivial congruence at modulus 1). Original good pairs have g<=Z, rough parts of q and q' coprime, and |j|>M/(UZ). The CRT inverses are of the actual reduced full moduli, not an unjustified removal of shared small factors.

Read Part3CoprimeKloostermanCRT (source header explicitly says SOURCE-ONLY; no claim of acceptance), P3BM001ActualSquareE2W4DrappeauSignedTrace and P3BM001ActualSquareE2W4SpectralReturn. Existing CRT phase factorization concerns a complete Kloosterman phase with coprime moduli. The actual determinant constraint alone does not identify the double-shift beta_0(m) conj(beta_0(m')) and rho_d(q)rho_d(q') with a complete Kloosterman sum and the original actual F041Beta packet. In particular the local zero-mass result cannot cancel the product by summing one variable with an arbitrary dependent weight. No valid spectral return connection found. Keep the original F041 NumericGates and eight classical inputs; no new assumption or replacement trace. The next genuine node is a bounded analytic estimate for G_0 using these actual reduced determinant congruences and signed weights. Do not repeat diagonal/collision work or further refine the zero-mass model without an actual consumer.

## 5. Exact regression, actually executed locally this turn

Python Fraction, sympy primerange/totient, random seed 4318. Actual output:
    PASS 180 cases; 360 zero-mass blocks; 182 ordered CRT pairs
Tests used synthetic real signed rough coefficients, two adjacent blocks, exact rational congruence and coprime means, prior collision masks and positive coprime modulus support. They checked blockwise zero mass, L1 bound, linearity of the exact centered discrepancy, zero unmasked residual mean, determinant identity, g|j, gcd(k,ab)=1 and both inverse residue identities. The asymptotic Brun reference estimate, actual Full87 policy and Lean kernel are NOT numerically certified. Reproduction:

```python
from fractions import Fraction as F
from random import Random
from math import gcd
from collections import defaultdict
from sympy import primerange, totient
r=Random(4318); cases=pairs=blocks=0
for _ in range(180):
    N=2*r.randrange(25,130); U=r.randrange(2,9); V=r.randrange(9,40); Z=r.randrange(2,7)
    I=range(U+1,2*U+1); J=range(V+1,2*V+1)
    P=list(primerange(2,Z+1))
    rough=lambda n: all(n%p for p in P)
    alpha={n:F(r.randrange(-3,4),5) for n in I if rough(n)}
    beta={m:F(r.randrange(-4,5),7) if rough(m) else F(0) for m in J}
    if not sum(rough(m) for m in J): continue
    mid=V+V//2
    parts=[list(range(V+1,mid+1)),list(range(mid+1,2*V+1))]
    if any(not sum(rough(m) for m in B) for B in parts): parts=[list(J)]
    model={}
    for B in parts:
        c=sum((beta[m] for m in B),F(0))/sum(rough(m) for m in B)
        model.update({m:c*rough(m) for m in B})
        assert sum(beta[m]-model[m] for m in B)==0
        blocks+=1
    res={m:beta[m]-model[m] for m in J}
    assert sum(res.values())==0
    assert sum(abs(v) for v in res.values())<=2*sum(abs(v) for v in beta.values())
    rho={q:r.randrange(-1,2) for q in range(7,30) if gcd(q,N)==1}
    def err(b):
        return sum((a*v*b[m]*(int((n*m-N)%q==0)-F(int(gcd(n*m,q)==1),int(totient(q))))
                    for n,a in alpha.items() for m in J for q,v in rho.items()),F(0))
    assert err(beta)==err(model)+err(res)
    assert sum((a*v*res[m]/int(totient(q)) for n,a in alpha.items()
                for m in J for q,v in rho.items()),F(0))==0
    X=defaultdict(list)
    for n,a in alpha.items():
        for m in J:
            if not res[m]: continue
            for q,v in rho.items():
                if (n*m-N)%q: continue
                h=(n*m-N)//q
                if not h or gcd(n*m,N)>1 or any(gcd(q,abs(h))%p==0 for p in primerange(Z+1,30)): continue
                X[n,h].append((q,m,v*res[m]))
    for (n,h), row in X.items():
        for q,m,w in row:
            for qp,mp,wp in row:
                if qp==q: continue
                j=(qp-q)//n
                assert qp-q==n*j and mp-m==h*j
                g=gcd(q,qp); assert j%g==0
                a,b,k=q//g,qp//g,j//g
                assert gcd(a,b)==1 and b*m-a*mp==N*k and gcd(k,a*b)==1
                if a>1: assert (m-N*k*pow(b,-1,a))%a==0
                if b>1: assert (mp+N*k*pow(a,-1,b))%b==0
                pairs+=1
    cases+=1
print("PASS",cases,"cases;",blocks,"zero-mass blocks;",pairs,"ordered CRT pairs")
```

## 6. Status and minimal next action

New mathematically paid reference component 1; exact zero-mean/CRT reduction 1 (with optional linear small-frequency estimate); new bound for G_0 0; new Lean accepted nodes 0; F closures 0; S1 closure 0. P1 session terminated; Slava, P2 and P3 SSE HTTP 429. Main skill read; supporting references previously unavailable. No new uncompiled Lean helpers, no cache build, no G19 modification, no new external input. Existing earlier candidates and accepted providers preserved. F041 same-family applicability and F043 genuine residual remain OPEN; matching density unchanged. Stop if the next attempt yields only algebraic CRT identities or a positive bound losing the actual signed correlation.
