# F043 — actual physical tail: restore original beta and pay a one-long modulus band
2026-12-10. Baseline c4d393cc61ebb04afafa945034f7f2e819ec8c09; S1 b=3/4, original frozen F043 shared with S2. Mathematical source-level result, not compiled Lean. No changed rho, original row, history, physical cap, coefficient, or width quantifier. No new external input. Manuscript source b09e5791235ea2249ebc100db9d728251b276efa, paper/release-20261106/en/coefficient-appendix.tex: coef:one-core, coef:core-summed, coef:one-rough-error, coef:prime-product-insertion.

## 1. Actual consumer and remove artificial amplitude/near restrictions
The real consumer checked_wide_brun_upper_from_signed_deep_physical_tail at P=17 is still open; the previous below-conductor payment is a mathematical argument awaiting Lean integration. Keep R=floor(sqrt(N)/log(N)^2097177), D=floor(N^(191/384)), J=max(floor(log(N)^Bexp),middleDivisorCutoff N ζ κ), T=farBetaThreshold P N, W=nearWidth N. Let C=max(D,R,J). Physical contribution in P3BActualFarLowBetaDeepPhysical is the same signed owner mode on q>C, N-coprime, with far low-beta centered discrepancy at physical e=q.

At primitive conductor cutoff 1, highDiscrepancy 1 is the entire nonprincipal discrepancy for N-coprime q (conductor 1 only principal); nonunit N terms in the character sum vanish. In all following expressions retain the original high cell complement, owner, unit and short filters. Let A(c)=modeHighRemainderAbove 1 c, E(c)=modeHighExactAbove 1 c, V(c)=modeHighNearAbove 1 c, B(c)=modeHighFarHighBetaAbove 1 c P. By highFarLowBeta_eq_restricted and exact character orthogonality, the physical far low-beta contribution at cutoff C is exactly
    A(C)-E(C)-V(C)-B(C).
Here lowBeta+highBeta is exactly the original beta; the coprime mask and mean are preserved. Use the actual physical-cap hypothesis, and previously accepted eventually_modeHighExactAbove_logAccuracy, eventually_modeHighNearAbove_logAccuracy, eventually_modeHighFarHighBetaAbove_logAccuracy at R=1. These three suppliers quantify D after the eventual threshold, so work at C and also at any other natural cutoff. Therefore the original physical far low-beta mode and A(C) differ by O(N/log^17 N); the same holds for their differences at C and any C' >= C. This route replaces the amplitude-truncated, far-restricted tail by the actual untruncated full discrepancy, rather than requiring a new deep-kernel bound. No new analytical input in this step. The previous below-conductor transfer remains uncompiled.

## 2. A new sufficient local payment on the actual owner, not arbitrary beta
Take the physical band C<q<=B0=floor(N^(54/100)). If C>=B0 it is empty (set C'=max(C,B0) in differences). Restrict attention to an actual Row whose original block pair contains a nontrivial dyadic occurrence of role one or logarithm, with lower endpoint U=2^k>1, such that
    M=product of lower endpoints of ALL other original occurrences <= N^(45/100).
This is a sufficient criterion on the original row, NOT a claim that every residual row has it or a newly certified occupied witness. It is a fixed conservative slice chosen for the exact power margin .01; no modification of wideOneBrunEligible or widening of target.

Use Row.selected_gate, Row.ownerAtom_beta_eq, Row.mediumMass_eq_divisorSum, attachMediumOwner_beta_eq_mixed_sum, normalized_split, and mellinTwist_mul: the exact original owner discrepancy expands into the product of normalized occurrences of the original two groups, with their respective original Mellin phases, and the original Owns C_owner restriction on the product of all variables other than the selected medium index i. Freeze ALL variables except the above one/log occurrence v, including the selected medium variable if v != i. All normalized coefficients have modulus <=1 by norm_normalizedOccurrenceFactor_le_one and unit phases. The number of frozen tuples is exactly M before zero coefficients, since card_selectedCarrier=lower for a dyadic or unit block. For each fixed owner and frozen tuple let m be the product of its variables, a its normalized coefficient. If v=i, the owner condition is independent of the free variable. If v!=i, let c be the product of the frozen complement variables (exclude i as well as v); for dyadic owner lower V, the remaining owner constraint is V<c*n<=2V, hence the free interval is
    (max(U,floor(V/c)), min(2U,floor(2V/c))].
If the owner is unit, c*n=1 has no solution for n>U>1, or the mask is independent when v=i. Empty intervals give zero. All masks are preserved; no replacement by an independent beta and no removal of the owner. This exact sum uses Row.mediumMass_eq_divisorSum and the normalized occurrence expansion, not an assumed factorization of lowBeta.

For a fixed owner, the coefficient on each q is the original rho times the original eligibility, cell, physical and band indicators. The unique small/rough product and label identity used by ownerError_le_active_pool imply this is a single coefficient of norm <=1, not a multiplicity over keys. Restrict to N-coprime q (other terms zero). This coefficient is independent of the free occurrence n; it can depend on the original owner, which is fixed during this application. The free profile is exactly longProfile k role (s.eta group) times the original roughOneSlot. Its norm <=1 and interval variation O(log N), including on arbitrary subintervals: sum of increments is a sub-sum of the full variation and its final endpoint norm <=1. Existing longProfile_intervalVariation_le and eventually_occupied_chartRoughness_brun_budget provide the chart and profile inputs at the original width and geometry. No differentiating the owner indicator.

## 3. Apply the existing actual one-long Brun supplier uniformly
Reuse private eventually_modulated_oneLong from P3BActualSingletonOneLong, with theta=99/100, not a new Brun estimate. For each frozen tuple, take its singleton short support {m} with coefficient M (real positive), and actual owner modulus coefficient above. The theorem's two mass conditions hold uniformly:
    M * sum_{q in band} |rho_owner(q)| <= M*B0 <= N^(.45+.54) = N^.99.
    M * H * sum_{q in band} |rho_owner(q)|/phi(q)
        <= 2 exp(width) N * (1+log N)^2,
where H<=2U, MU is the product of original lower endpoints and <= exp(width) N by occupied actual_block_product_window and chartWeight_ne_zero_geometry. The totient sum follows q/phi(q)<=tau(q), sum_{q<=B0}tau(q)/q<= (1+log B0)^2. All constants fixed before N, actual row, owner and tuple. Apply the supplier at accuracy A=20 (or any larger fixed exponent); take K in its logarithmic mass hypothesis large enough for the fixed mean constant, independently of the chart rank parameter. Divide by M>0 (linearity), multiply by frozen weight a of norm<=1. The bound per tuple is O(N/(M log^19 N)). There are at most M such tuples. Sum gives O(N/log^19 N) per actual owner. Aggregate at most 13 owners and original modeScalar<=36 log^2 N. The band of A(C) is O(N/log^17 N). By section 1 the same band of the original physical far low-beta mode has that accuracy. All constants/thresholds precede original rows and their owners.

Thus for original rows satisfying this one-long mass criterion, the only remaining physical estimate may start at max(C,B0) instead of C. On other original rows the full physical tail remains. This is a genuine sufficient mathematical payment for a precise subfamily and band, NOT a claimed removal of a known nonempty actual family, and not a proof of the top band q>N^.54 or F043. It does not need uniform F041 applicability to the remaining cells. Original global wide one-long proof only consumes M<=N^.39; this proof preserves the owner restriction and uses the lower physical cap instead. The same-group two-long selection is not pursued: it does not automatically satisfy original short-product/geometry conditions. No new roles, policy or analytic route outside the frozen source.

## 4. Exact finite regression, actually run locally
Synthetic four-occurrence rational signed weights, right-closed blocks, one selected medium index, an arbitrary free index (including free=medium), varying dyadic-style owner interval, coprime physical moduli and arbitrary signed coefficients. Compare direct product sum to frozen-tuple interval sum exactly. Python 3 output: PASS 300 signed rational owner-window tests; 15 nonzero cases; 3737 frozen tuples. This only verifies the owner-window algebra on finite samples, not occupancy of actual rows or analytic saving.

```python
from random import Random
from fractions import Fraction as F
from math import gcd,prod
from itertools import product
r=Random(4313)
Ntests=300; nonzero=0; terms=0
for j in range(Ntests):
    N=r.randrange(2,90)*2; L=[r.randrange(1,5) for _ in range(4)]; bank=[list(range(u+1,2*u+1)) for u in L]; i=r.randrange(4); v=r.randrange(4); V=r.randrange(1,30); D=r.randrange(1,12); B=r.randrange(D+1,22)
    weights=[{x:F(r.randrange(-3,4),4) for x in xs} for xs in bank]
    weights[v]={x:F(x,2*L[v]) if gcd(x,6)==1 else F(0) for x in bank[v]}
    qs=[q for q in range(D+1,B+1) if gcd(N,q)==1]; rho={q:r.randrange(-1,2) for q in qs}; phi={q:sum(gcd(x,q)==1 for x in range(1,q+1)) for q in qs}
    def kernel(q,x): return F(int(x%q==N%q))-F(int(gcd(x,q)==1),phi[q])
    direct=sum((rho[q]*prod(weights[k][p[k]] for k in range(4))*kernel(q,prod(p)) for q in qs for p in product(*bank) if V<prod(p[k] for k in range(4) if k!=i)<=2*V),F(0))
    frozen=F(0); short=[k for k in range(4) if k!=v]
    for a in product(*(bank[k] for k in short)):
        vals=dict(zip(short,a)); m=prod(a); w=prod(weights[k][vals[k]] for k in short)
        if v==i:
            lo,hi=L[v],2*L[v]
            if not V<m<=2*V:continue
        else:
            c=prod(vals[k] for k in short if k!=i)
            lo=max(L[v],V//c);hi=min(2*L[v],(2*V)//c)
        for q in qs:
            frozen+=rho[q]*w*sum((weights[v][n]*kernel(q,m*n) for n in range(lo+1,hi+1)),F(0))
        terms+=1
    assert direct==frozen
    nonzero+=direct!=0
print(f'PASS {Ntests} signed rational owner-window tests; {nonzero} nonzero cases; {terms} frozen tuples')
```

## 5. Minimal next steps and evidence boundary
First verify the occupancy / actual remaining mass criterion (if empty or already paid, discard this optional band adapter). Then compile the direct physical restoration adapter and previous below-conductor payment, followed only by the occupied band adapter if justified. Reuse accepted oneLong supplier, normalized coefficient/owner and mask identities; no new core or new global numerical certification. P1 session terminated, Slava/P2 returned HTTP 429 on this turn; no new Lean build or axiom audit. Previous compiled evidence retained. Original F and S1 closure increments 0; new certified finite coverage 0; actual occupancy of the sufficient band unknown. Remaining actual F041 applicability, matching density, high physical tail and complementary noneligible rows unchanged. Formal integration cost and hard mathematical cost unknown. Do not report this as accepted coverage or a full physical-tail estimate.
