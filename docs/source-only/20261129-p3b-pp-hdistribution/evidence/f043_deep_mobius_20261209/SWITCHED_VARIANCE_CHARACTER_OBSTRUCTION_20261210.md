# F043 — a character-coherence obstruction to the switched zero-mass variance route

Baseline daab9c60cf97027cb1bfa2d8845ee5a6778fda4b. S1 b=3/4; frozen F041/F043 and S2 unchanged. This is a rigorous mathematical obstruction to an estimate based ONLY on the relaxed post-switch properties, NOT a counterexample to the actual Full87 coefficient or manuscript theorem. No new external input, new Lean declaration, policy change or required hypothesis. Preserve the previous valid reference, diagonal and collision payments. The actual hTail remains OPEN.

## 1. Synthetic test family with the same scale and coarse arithmetic constraints

Let N=6^D tend to infinity, L=log N, Z=N^(1/(log log N)^3), U=floor(N^(1/5)), V=floor(N/(4U)), M=2^floor((59/100)*log_2 N). These are fixed exponents within the post-switch medium-length and physical cap windows: U<<N^(1/3+1/2000), UV~N/4, M>N^(1/2), 2M<N^(3/5) eventually. This is a model of the local relaxed arithmetic conditions, NOT a constructed actual occupied Row. Set I={U<n<=2U: P^-(n)>Z}, J={V<m<=2V: P^-(m)>Z}, alpha=1 on I. Let chi be the nonprincipal real character modulo 3. For each of the four disjoint intervals
    (1.00,1.01], (1.02,1.03], (1.04,1.05], (1.06,1.07]
scaled by M^(1/4), choose one prime p_i==1 mod 3. The pool Q consists of their products, each with coefficient rho(q)=+1. The product of the lower endpoints is >=1, of the upper endpoints is <2. Distinct intervals ensure squarefreeness and unique tuple-to-product mapping. Eventually every p_i>Z and q is N-coprime, high rank 4, in [M,2M), and q==1 mod3. This artificial choice of Q and rho is NOT asserted to be a subset selected by the actual Full87 keep/tag, regular/Brun exclusions or attachment. It also does not instantiate the true HB complementary beta. It is useful because it satisfies squarefreeness, boundedness, modulus roughness, size and same-sign high rank, so a generic bound relying solely on those conditions cannot work. All original Full87 source and evidence untouched.

The original prime Siegel-Walfisz specialization (1106 coefficient-appendix.tex around coef:small-aux-SW and the original prime-slot application) at modulus 3 gives reciprocal mass >>1/L in each fixed multiplicative prime interval. By unique factorization:
    T_Q=sum_{q in Q} 1/phi(q) >= sum_{q in Q}1/q >> L^-4.
The modulus-1 prime specialization with arbitrary logarithmic accuracy yields sum_{p<=t}1/p=log log t+O(1) by partial summation, hence the elementary Euler product prod_{p<=Z}(1-1/p) >> 1/log Z >> 1/L. This uses only already registered original prime input; no new prime estimate. The original Brun-order/gap, with y=Z^(2 floor((log log N)^2)+1)=N^o(1), shows |I|>>U/L, |J|>>V/L. For any fixed polylogarithmic subdivision of (V,2V] into B_i as in SWITCHED_LOCAL_ZERO_MASS_CRT_20261210.md, each block has |J intersect B_i|>>|B_i|/L. For the two unit classes mod3, expanding either original Brun polynomial counts integers in a block in a fixed class mod3 with d|m: zero if 3|d, otherwise length/(3d)+O(1). Both classes have identical polynomial main terms, and the original gap is smaller than any fixed log power. Therefore
    sum_{m in J intersect B_i} chi(m)=O_A(|B_i|/L^A)
uniformly, absorbing the O(y) endpoint errors (all B_i lengths >=N^c/polylog N).

Take beta(m)=chi(m)1_J(m). In each B_i subtract the same rough reference as the previous note:
    c_i=sum_{m in J intersect B_i}chi(m)/|J intersect B_i|,
    beta_0(m)=(chi(m)-c_i)1_J(m) on B_i.
Then every block has exact zero mass, |c_i|=O_A(L^-A), |beta_0|<=2, and the previous linear low-frequency estimate holds if the block partition is sufficiently fine. The synthetic alpha is an original *type* of rough one-slot and has the original rough SW estimate, but beta is synthetic, not the actual HB complement. No transfer of this example to the actual coefficient is claimed.

## 2. Many tuples, coherent phase inside every switched fibre

Count T retained unweighted triples (n,m,q) in I x J x Q with nm==N mod q. Exact product nm=N cannot occur because n,m are coprime to 6. The original oneLong theorem (P3BActualSingletonOneLong.eventually_modulated_oneLong) applies to these synthetic coefficients with f=1, theta=19/20: |I|*|Q|<<N^(.2+.59)<N^.95; |I|*2V*sum 1/phi(q)<<N log^2 N. Hence the full congruence count differs from the exact coprime mean by O_A(N/L^A). The already established rough coprime-mean correction (same F044 finite supplier) gives
    T_full = |I||J| T_Q + O_A(N/L^A) >> N/L^6.
All target collisions are absent since gcd(nm,N)=1. The large-prime quotient collision payment from SWITCH_COPRIME_COLLISION_PAYMENT_20261210.md uses only roughness, divisor moments and modulus cap and applies to this synthetic pool as well; remove its contribution O_A(N/L^A). Thus T retained >> N/L^6. Set h=(nm-N)/q, H=floor(Y/M) with Y=2N (covers all products). As before 0<|h|<=H. Since 3|N, q==1 mod3 and 3 does not divide n or m,
    n*m==h (mod3), so chi(m)=chi(n)*chi(h).
In particular 3 does not divide h for any nonzero retained tuple. For fixed (n,h) all q contributions have the SAME phase, even though beta_0 has exact local zero mass. Define X_0(n,h) as in the previous switched zero-mass variance, using precisely these retained tuples and beta_0. Let t(n,h) count the retained q. Then
    chi(n)*chi(h)*X_0(n,h) >= (1-max_i|c_i|)*t(n,h).
At an empty fibre X_0=0. The local multiplier is K=2H*|I| (alpha=1). Cauchy applied to this phase-corrected sum over all n,h gives
    K * sum_{n,h}|X_0(n,h)|^2
      >= (1-max_i|c_i|)^2 T^2 >> N^2/L^12.
The diagonal and symmetric exceptional four-predicate estimates of the previous notes apply to this synthetic pool (proofs use only the same scale, rough support, |rho|<=1, divisor bounds and collisions, with no need for Full87). In particular K*(D_0+|E_0|)=O_A(N^2/L^A) for arbitrary fixed A. Therefore the surviving good-pair correlation satisfies
    K*max(0,G_0) >> N^2/L^12.
This contradicts the proposed GENERIC sufficient estimate O(N^2/L^40) on the relaxed class. It does not contradict that estimate for the actual arithmetic HB/Full87 weights, and cannot be used as a counterexample to the manuscript.

## 3. This is a Cauchy loss, not a counterexample to the direct discrepancy

The synthetic original signed LINEAR error itself can be paid by the original Brun expansion. For n coprime to q the congruence is one primitive class m mod q. The two mod3 unit classes combine with it to form two classes mod 3q. Each original Brun divisor d with 3|d has zero terms; if 3 does not divide d, gcd(d,q)=1 because all q prime factors exceed Z. The two expanded progression counts have identical main term, errors O(y) and gap O(V*epsilon_N/q+y). Taking the difference (chi) gives O(y+V*epsilon_N/q). For n not coprime q both congruence and mean vanish. The exact coprime mean is also small: expand the condition gcd(m,q)=1 by its 16 divisors (q has four distinct primes), combine each with the two mod3 unit classes and Brun d, obtaining identical main terms and error O(y+V*epsilon_N), then divide by phi(q). Summing over n and q costs O(U*|Q|*y + UV*epsilon_N*sum_q(1/q+1/phi(q)) + U*y*sum_q1/phi(q)), which is O_A(N/L^A) since U*|Q|<<N^.79 and y=N^o(1). This pays the synthetic beta=chi rough error; the reference beta_ref has already been paid by the original oneLong supplier (block constants polylog), so the synthetic beta_0 error is also O_A(N/L^A). The positive switched variance therefore can be very large despite the desired original linear discrepancy being small. It has lost the nonprincipal oscillation chi(h) in the outside variable. The ordinary low-conductor theorem is not an estimate for this artificially positive variance.

## 4. Actual finite test executed in local container

No claims of actual Full87 coverage. Finite proxy uses q>=M with q<2M, q squarefree, at least two prime divisors, q==1 mod3, gcd(q,30)=1; roughness cutoff Z=5. It uses the stronger gcd(h,q)=1 deletion for this finite check. This is not the four-prime asymptotic model and does not certify asymptotic estimates. Python Fraction checks exact phase equality, exact reference mass and K*variance>=T^2*(1-|c|)^2. Actual output (N, |I|, |J|, |Q|, retained triples, occupied fibres, c, K*variance as float, linear sum squared as float):
    1296 2 13 1 0 0 -1/13 0.0 0.0
    7776 3 39 11 3 3 1/39 1099.1715976331361 1.1597633136094674
    46656 5 136 25 18 18 0 32760.0 16.0
    279936 8 602 130 173 105 0 1533168.0 9.0
All assertions passed, actual exit 0. Reproducible script:
```python
from fractions import Fraction as F
from collections import defaultdict
from math import gcd
from sympy import factorint
for N,U,V,M in [(6**4,7,46,64),(6**5,13,149,256),(6**6,23,507,512),(6**7,31,2257,2048)]:
    rough=lambda n:gcd(n,30)==1
    chi=lambda n: 1 if n%3==1 else -1 if n%3==2 else 0
    I=[n for n in range(U+1,2*U+1) if rough(n)]
    J=[m for m in range(V+1,2*V+1) if rough(m)]
    Q=[q for q in range(M,2*M) if q%3==1 and rough(q) and all(e==1 for e in factorint(q).values()) and len(factorint(q))>=2]
    if not I or not J or not Q: continue
    c=F(sum(map(chi,J)),len(J)); X=defaultdict(F); count=0; total=F(0)
    for n in I:
        for q in Q:
            if gcd(n,q)>1:continue
            m0=(N*pow(n,-1,q))%q
            for m in range(m0+((V-m0)//q+1)*q,2*V+1,q):
                if not rough(m):continue
                h=(n*m-N)//q
                if h==0 or gcd(h,q)>1:continue
                assert chi(m)==chi(n)*chi(h)
                X[n,h]+=chi(m)-c;count+=1
                total+=chi(m)-c
    H=(4*U*V+N)//M
    K=2*H*len(I)
    var=sum(x*x for x in X.values())
    assert sum((chi(n)*chi(h)*v for (n,h),v in X.items()),F(0))>=count*(1-abs(c))
    assert K*var>=count**2*(1-abs(c))**2
    print(N,len(I),len(J),len(Q),count,len(X),str(c),float(K*var),float(total**2))
```

## 5. Stop decision and next indispensable action

The prior algebraic CRT is valid but does not realize the existing F041 actual signed Poisson packet, and no source-level spectral estimate for the actual G_0 was found. F041 same-family conditional root and regular packet/sieve applications checked in the exact current branch; the original MediumAdmissible constraints are still present. Stop the generic (n,h) Cauchy/zero-mass route: it is too strong on the relaxed class, even when the direct linear error is small. Do not add further diagonal/CRT/mean-reference wrappers. A restart requires actual HB/Full87-specific correlation input removing this coherence, or a signed outer h summation that retains its oscillation. Otherwise return to the original direct signed full mode target and/or independently necessary F041 actual same-family classical applicability. Preserve all mathematically valid earlier payments; do not promote uncompiled results or change the F formula. No new bound on actual G_0, no new accepted Lean declarations, no F closure or S1 closure. Slava SSE 429, P1 session terminated. Main skill read, supporting reference files previously unavailable. Actual finite test ran locally; no compiler or cache rebuild. New result: one precise obstruction to an over-strong generic sufficient proof, not a solved analytic node.
