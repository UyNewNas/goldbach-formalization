# F043 — owner-preserving two-long payment at the actual modulus-band scale

Baseline 6631d0d0f9f8d83155c10e7a576505acb9a5e43f. S1 b=3/4, frozen F041/F043 and S2 unchanged. Mathematical estimate using the original manuscript two-long Brun supplier, NOT Lean acceptance. No new external input or changed Full87 policy. This is a direct payment of an original physical owner sum, not a positive switched variance, and not a proof of the whole residual.

## 1. Exact target and sufficient slice

Use the direct full projection of DIRECT_FULL_PROJECTION_20261210.md (P=17, C=max(R,D), cap floor(N^(3/5))). Fix an actual occupied Row and owner C_owner. Keep exactly the original signed physical coefficient rho_d(q), including the owner-specific high-cell complement, unit-slot exclusion, physical cutoff and target coprimality. By the previously read exact owner reindexing it has modulus at most one per positive physical q. In this round intersect it with q<=floor(N^theta), for a fixed 0<theta<=3/5. If the band is empty the statement is immediate.

In the original concatenated HB occurrence word choose ANY two distinct dyadic slots with lower endpoints X_1,X_2>1 and roles one or logarithm. They may lie in the same HB group, or in different groups. Let M be the product of the lower endpoints of all remaining slots (including the selected medium slot if it is not one of the two free slots). Use the sufficient criterion
    M <= N^s,    s+3*theta/2<1,
for fixed s>=0. The margin must be fixed before eventual N. This is a slice of the original target, not a new eligibility policy, and no hypothesis is added to hTail. Existing wideBrunEligible and wideOneBrunEligible remain unchanged.

Source reuse: P3BActualMediumAtomSum.Row.selected_gate, Row.ownerAtom_beta_eq, Row.mediumMass_eq_divisorSum, Row.full_product_eq_selected_complement, and P3BActualMediumComplement.attachMediumOwner_beta_eq_mixed_sum. These give the original normalized occurrence expansion with both Mellin phases and exactly one complementary product owner mask Owns C_owner. The previous PHYSICAL_OWNER_ONELONG_BAND proof freezes all but one slot. We instead freeze all but two. All original normalized occurrence weights have norm <=1; the two free weights are their normalized one/log profiles times the common rough indicator, with interval variations bounded by a fixed power of log N (use longProfile_intervalVariation_le, or its proof for the normalized profile). No role scalar is needed in the short tuples: the original common modeScalar is restored outside the owner sum.

Write U=d.U for the selected slot lower endpoint and V=lower C_owner. The actual owner carrier is in (V,2V] for V>1, and {1} for the unit owner. The selected slot is in (U,2U], and the existing family licences, applied through Row.ownerAtom_in_family, give U<<N^(1/3+zeta/2), UV<<N and zeta<=1/1000 in the original regime. This exact U bound was rechecked in exists_actual_medium_family_nonmodulus_licences in the latest branch. The positive product carrier is [1,Y], Y=ceil(8192 exp(width) N). If the actual owner sum has no admissible occurrence tuple, it is zero. Otherwise the product of all slot lower endpoints M X_1 X_2<=Y (each actual tuple is above its lower endpoints). Thus the joint two-long endpoint budget M*(2X_1)*(2X_2)<<N, including any smaller intervals. The number of frozen tuples before coefficient zeros is exactly M, including unit slots; the frozen normalized coefficient has norm <=1. The selected gate is its literal slot support and does not impose an additional two-free-variable constraint. Keep the original owner restriction exactly as below.

## 2. Preserve the owner in a bounded number of rectangles

Fix a frozen tuple, with frozen product m_0. If one of the two free slots is the selected medium slot, the owner restriction involves only the other free variable v and a fixed complementary product c. Thus it is just the exact right-closed interval V<c*v<=2V intersected with the original v carrier, as in the previous one-long proof. The free selected variable remains in its original carrier. If the owner is unit, at least one of the free slots is a nonselected dyadic slot with values >1, so there are no tuples.

Otherwise both free slots n,v belong to the complement and the selected value n_0 is frozen. The exact owner mask is V<c*n*v<=2V for a positive integer c fixed by the remaining complementary slots. Choose eta=L^(-B), L=log N, B fixed later. Split the n interval (X_1,2X_1] by consecutive real endpoints t_j with t_0=X_1, t_(j+1)=min(2X_1,(1+eta)t_j). There are O(eta^-1) intervals, since log(1+eta)>=eta/2 for eta<=1. In each use the disjoint integer interval (floor t_j,floor t_(j+1)] and retain v only if
    V < c*t_j*v  and  c*t_(j+1)*v <= 2V.
This is an ordinary right-closed integer interval after intersecting with (X_2,2X_2]. Every retained pair satisfies the true mask, and every omitted true pair satisfies
    V < c*n*v <= (1+eta)V
    or  2V/(1+eta) < c*n*v <= 2V.
This follows from t_j<n<=t_(j+1)<= (1+eta)t_j. No approximating values are inserted in the signed sum: the approximation is an exact disjoint retained subset plus an exact omitted subset. The same actual q coefficient and congruence/coprime mean are used in each. This avoids assuming the two long variables are in distinct original groups, or dropping the owner's complementary product condition.

## 3. Pay the omitted owner strip directly, uniformly over all frozen tuples

Do not pay the strip once per frozen tuple. Sum omitted tuples back into the actual product coefficient A_bad(x). It is supported on x=n_0*m with U<n_0<=2U and m in the two thin bands above. Every x has coefficient modulus at most d12(x) and is rough at the original chart cutoff, by the literal normalized occurrence expansion (at most twelve factors). Let E be the set of all such x<=Y. Counting pairs (n_0,m) bounds
    |E| << U*(eta V+1) << eta N+U.
This counts m as an integer, not an interval of arbitrary x of length eta*n_0*V. The selected value may vary across frozen tuples, but the owner V is fixed. The bound does not multiply by M.

For x!=N the number of physical q with x==N mod q is <=tau(|x-N|). Use Holder (2,4,4) on 1_E, |A_bad|, tau, and the prior rough occurrence moment from ROUGH_CLUSTER_22_PAYMENT:
    sum_{x in E,x!=N}|A_bad(x)| tau(|x-N|)
       << N*(eta+U/N)^(1/2) * L^(15/4) * (log log N)^J.
Indeed sum |A_bad|^4 << N*(log log N)^J' by domination by rough d12^4; sum tau(|x-N|)^4 << N*L^15 by tau^4<=d16 and multiplicity at most two. For the exact x=N term use the existing separate divisor subpower payment O(N^.7) (no tau(0)). For the coprime mean, sum_q 1/phi(q)<<L^2 and Cauchy with 1_E give O(N*(eta+U/N)^(1/2)*L^2*(log log N)^J). Since U/N decays by a fixed power and B can be chosen before N, take B=2A+14 for desired owner accuracy A; both bounds are O_A(N/L^A). All original weights remain in the exact expression and are dropped only in these absolute majorants. No claim that a specific owner has an omitted tuple.

## 4. Reuse the exact original sharp two-long estimate on the retained rectangles

Read P3BSharpTwoLongRough.norm_twoLongJointSignedError_Ioc_rough_le at baseline. Unlike the fixed .6 specialization in P3BSharpTwoLongReserve.eventually_twoLongJointSignedError_logAccuracy_of_mass_exponent, this actual finite theorem takes arbitrary modulus endpoint R. For rho norm<=1, N-coprime q, R=floor(N^theta), it bounds the two-long signed error by
    J * [(Var(f)Var(g) z^(2h)+2 z^(2(h+1))) * 8 R sqrt(R)(1+log R)^5
      + 16 H_1 H_2 E_h(1+E_h)(1+log R)].
Here J is the short mass, H_1,H_2 upper endpoints, z original rough cutoff, h original even Brun rank, E_h its factorial gap. Use singleton short support {m_0} with coefficient equal to the actual frozen weight. Thus J<=1, and all parameters can vary with the tuple and rectangle while the finite bound is uniform. The profiles have norm<=1; their variation on a subinterval is bounded by the full interval variation plus a bounded endpoint norm. The same original rough-cutoff budget gives z^(h+1)=N^o(1), E_h=O_D(L^-D) for every fixed D. (These are the very same existing Brun budget facts used in P3BSharpTwoLongReserve.) If the variable is logarithmic, use its normalized profile, not an unnormalized log. Apply the theorem directly on each retained rectangle. The kernel is exactly the original congruence minus the primitive coprime mean on m_0*n*v. There is no independent-mean or arbitrary Fourier estimate.

After sum over at most M frozen tuples and O(L^B) rectangles each, the first term is
    << L^B * M * N^(3theta/2+o(1))
    <= N^(s+3theta/2+o(1)).
The fixed log powers are included in o(1); since s+3theta/2<1, this is O_A(N/L^A). The second term is
    << L^B * M*(2X_1)*(2X_2)*E_h(1+E_h)*(1+log R)
    << N*L^(B+1)*E_h(1+E_h)=O_A(N/L^A).
For theta>0, R>=1 eventually. All constants and the logarithmic precision are fixed before N, actual row, owner and tuple. This is a direct specialization of the EXISTING sharp two-long completion, not a new analytic theorem. Adding the strip payment establishes the original owner signed error on this precise band and row criterion at arbitrary fixed log accuracy.

In particular A=19 and the original <=13 owners and modeScalar<=36 L^2 give O(N/L^17), with exactly the original scalar and signed coefficient. For a band with upper endpoint N^.52 the sufficient short exponent can be .20 (margin .02); for .54 it can be .18 (margin .01); for the full .60 cap it must be strictly below .10. These examples are arithmetic budgets, NOT claims that these slot patterns are actual occupied residual rows or that they contribute nonzero discrepancy. They demonstrate why a local cap can improve the sufficient condition beyond the fixed .09 budget and why one free variable alone is not enough for many two-long patterns. No actual positive occupied witness has been verified this round. The result is a uniform implication for the literal actual rows satisfying the criterion; it does not assert the remaining actual set is empty. In particular high nonclustered fallback moduli can still require a genuinely new signed estimate.

## 5. Exact finite regression (executed locally)

Python 3, Fraction, sympy.totient, random seed 4342. Actual exit 0:
    PASS 160 cases; 3024 rectangle pairs; 746 boundary pairs
Synthetic right-closed integer rectangles with exact owner mask, signed rational weights and exact coprime congruence mean. Checks disjointness, inclusion, omitted strip and exact signed decomposition. Not a Full87 numerical certificate or Lean acceptance.

```python
from fractions import Fraction as F
from random import Random
from math import gcd
from sympy import totient
r=Random(4342); cases=miss=kept=0
for _ in range(160):
    u,v,c,V,sel=(r.randrange(2,22),r.randrange(2,25),r.randrange(1,8),r.randrange(10,1600),r.randrange(2,12)); eta=F(1,r.randrange(3,14)); N=r.randrange(50,400)*2
    Q=[q for q in range(5,16) if gcd(q,N)==1]; rho={q:r.randrange(-1,2) for q in Q}
    def w(n,m): return F((n%5)-2,3)*F((m%7)-3,4)
    def k(n,m,q):
        x=sel*c*n*m
        return int((x-N)%q==0)-F(int(gcd(x,q)==1),int(totient(q)))
    raw={(n,m) for n in range(u+1,2*u+1) for m in range(v+1,2*v+1) if V<c*n*m<=2*V}
    rect=set(); a=F(u)
    while a<2*u:
        b=min(F(2*u),a*(1+eta))
        for n in range(u+1,2*u+1):
            if not a<n<=b:continue
            for m in range(v+1,2*v+1):
                if V<c*a*m and c*b*m<=2*V:
                    assert (n,m) not in rect
                    rect.add((n,m))
        a=b
    assert rect<=raw
    for n,m in raw-rect:
        x=c*n*m
        assert V<x<=V*(1+eta) or F(2*V)/(1+eta)<x<=2*V
    def total(S):return sum((rho[q]*w(n,m)*k(n,m,q) for n,m in S for q in Q),F(0))
    assert total(raw)==total(rect)+total(raw-rect)
    cases+=1;miss+=len(raw-rect);kept+=len(rect)
print('PASS',cases,'cases;',kept,'rectangle pairs;',miss,'boundary pairs')
```

## 6. Terminal delta and stopping condition

One new mathematical direct two-long owner-band estimate (including same-group slots and true owner mask), one executed finite algebra regression. No new Lean declaration, compilation, kernel acceptance, numerical certificate coverage, or F closure. P1 session terminated; Slava SSE 429 on this turn; other compiler statuses not rechecked this turn. Main skill read; references previously unavailable. F041 candidates unchanged, no G19 or other line changes. Next indispensable action: check whether the original occupied residual has a verified actual subfamily meeting this new criterion but outside both prior wide branches, then integrate only if it pays a real additional necessary part; otherwise stop this route and attack the original signed interior sum. Do not build an additional general rectangle library or claim all Full87 histories are covered. F041/F043 remain OPEN.
