# F043: nonclustered actual fallback support has positive harmonic mass; top-rank parity does not telescope

Baseline bdda52d27ecbf9a95991f9bfa65f3f0a10848a36. Active S1 b=3/4, original F041/F043 and S2 unchanged. New mathematical obstruction to two specific proof methods on the remaining physical remainder. No new analytic saving, no Lean closure, no policy change. Preserve all previous slice payments. Use the actual source proof of P3BHistoricalThirdFallbackWitness.historical_word_outside_medium, P3BOriginalFull87FallbackWitness.keeps_cluster_prefix and actual_full87_outside_medium, P3BActualTaggedRemainderCeiling.eventually_large_raw_word_in_owner_complement. Same parameter assumptions: delta>0, d.m>=1, e<=1/10000, omega<=1/60000, ell>0, fixed positive tau, original moving scale/width conditions, actual keep/tag and physical cap.

## 1. Actual nonclustered support with nonvanishing harmonic mass

Let r=32768, v=5977/10000, V=5978/10000. The strict rational interval
    v/(r-3) < t < U < V/(r+2)
is nonempty: its outer length is 18/67106815625>0. It is inside the interval used by exists_diagonal_interval, which may be restricted to avoid the same finite mesh endpoints and choose one open subinterval in a single mesh cell. All the original numerical first-stop, first-coordinate, missed lookup and eighth-rank tests in the proof of historical_word_outside_medium apply to this smaller interval. More explicitly, choose a point in the displayed open interval outside the finitely many endpoints; then shrink around it inside one cell. The proof of exists_diagonal_interval uses only these bounds and finiteness, not a special prime tuple. The same hstop estimate follows from the same bound on the mesh upper endpoint. t>1/60000.

Choose r mutually disjoint closed exponent intervals [a_i,b_i] strictly inside (t,U), each of positive length and separated by a fixed positive gap g. For every sufficiently large N=2^D choose one prime p_i from each (N^a_i,N^b_i]. All such tuples consist of distinct odd primes, roughPrimeUniverse membership holds since a_i>omega and b_i<19/96, and the sorted word satisfies the original prefix conditions:
    (max p)^(r+2)<N^V<=N^HistoricalThirdCoarse.initial e;
    all log prime coordinates lie in the same missed diagonal cell;
    first coordinate <=mu, eighth test <=1/100 and original firstStop.
These are exactly hAdm, hs1, hs2, hs3, hs8, hOld of the existing proof, with no dependence on dyadic consecutiveness. Hence keeps_cluster_prefix supplies actual raw retention. The even-word rho_one_of_even_raw_word gives actual attached rho=1 at the product of each tuple, with small factor 1, independently of tag values. All q in the Cartesian product family T_N satisfy
    N^v < q < N^V < N^(3/5).
The existing owner-complement lemma places such q in every occupied owner's actual unpaid cell; it is outside the old Medium ceiling and physical cutoff C for large N. This statement is about coefficient support, not a proof of nonzero actual discrepancy or a particular nonempty actual row sum. No new owner existence is needed for the support obstruction.

Each pair of distinct selected primes has ratio >=N^g eventually. For every fixed B, the ratio eventually exceeds 2^32768*(log N)^B. No q in T_N is in the paid S22 slice, since its full prime factor list is exactly the r separated factors.

By unique prime factorization, the tuple-to-modulus map is injective, so
    sum_{q in T_N} 1/q = product_{i=1}^r sum_{N^a_i<p<=N^b_i}1/p.
For each fixed 0<a<b, the elementary Chebyshev bounds c*x/log x<=pi(x)<=C*x/log x, via partial summation, give
    sum_{N^a<p<=N^b}1/p >= c*log(b/a)-O(1/log N).
Only positivity is required. For clarity the lower prime bound follows from binom(2n,n)>=4^n/(2n+1) and v_p(binom(2n,n))<=floor(log_p(2n)), hence binom(2n,n)<=(2n)^pi(2n); the upper is the elementary dyadic central-binomial prime count (primes n<p<=2n divide the binomial coefficient, giving count <=2n log2/log n, sum dyadic intervals). Thus no new external distribution input. Taking all intervals fixed before N and the product over finite r gives liminf along N=2^D of harmonic mass >= product_i (c/2)*log(b_i/a_i)>0. It may be extremely small, but is independent of N. Therefore there is no bound O(log^-A N) for A>0 for the harmonic mass of this actual nonclustered support. This defeats a blanket support-sparsity payment, not every possible method for estimating the actual convolution.

## 2. Exact top four raw parity layers do not cancel pointwise

Use any one word of r primes from these intervals. For every subset of its primes the original prefix tests still hold (same upper bound and common missed cell, with shorter prefix); keeps_cluster_prefix applies with the same data. In particular every subset S of size r,r-1,r-2,r-3 has product q_S>N^v by (r-3)t>v. Any subset of size <=r-4 has product <N^v, because
    (r-4)*V/(r+2)<v
with exact margin 1549/163850000. Thus the cut q_S>N^v isolates precisely the four top raw ranks in this Boolean family. The raw coefficient is the literal Möbius sign by outer_of_raw and coefficient_eq_rank_sign. For even rank the attachment at small factor 1 is verified by the existing even witness. For odd rank the analogous lower small coefficient at 1 is one by the original empty-prefix Rosser definition and L>1; no Lean binding of that odd case or extension of eventually_large_raw_word_in_owner_complement to odd ranks is claimed here. The following is stated for the raw signed block, not the full attached consumer, so it does not depend on a not-yet-checked odd attachment or owner eligibility.

For a nonzero integer h divisible by the whole q, the complete congruence indicator on every q_S in this top slice is one. Hence the actual raw signed congruence subtotal on this divisor family is
    sum_{k=0}^3 (-1)^(r-k)*binom(r,k) = -binom(r-1,3)
    = -5862988333055.
This is the partial-binomial identity, rather than the zero obtained by summing all 2^r subsets. To avoid restricting to near products, choose h=q*floor(N/(2*q)); for large N, N/3<=h<=N/2, so x=N+h is far from N and N,x are coprime to all q_S (N is a power of two and q_S odd). The centered exact mean of this RAW subfamily is bounded in absolute value by
    sum_{k=0}^3 binom(r,k)*max_{q_S}1/phi(q_S) = o(1)
since each q_S>N^v and q_S/phi(q_S)<=2^r. Thus the raw centered congruence subtotal still tends to the nonzero binomial value. The cut N^v is an exact top-level sub-slice of the physical range, not a substitute for the actual cutoff C. Lower ranks and moduli outside this single divisor family may cancel it. Moreover A_d(x) may vanish; no claim of a lower bound for the weighted actual signed mode or even a nonzero term in the actual convolution. This strictly rules out the proposed algebraic argument that all retained top-rank signs telescope by themselves before arithmetic averaging. It is NOT a counterexample to F043 or the frozen theorem.

## 3. Actual arithmetic regression

Executed local Python 3 with exact Fraction and math.comb, using an example pair t,U at trisection of the outer interval (not claiming those particular values avoid every fixed mesh; the existence/shrinking argument above handles that). Exit 0:
    intervals 32768 PASS
    lo<hi gap 18/67106815625
    upper r-4 gap 1549/163850000
    signed top4 -5862988333055

Code:
```python
from fractions import Fraction as F
from math import comb
r=32768
lo=F(5977,10000)/(r-3); hi=F(5978,10000)/(r+2)
assert lo<hi
assert (r-4)*hi<F(5977,10000)
assert lo>F(1,60000)
t=lo+(hi-lo)/3; u=lo+2*(hi-lo)/3
step=(u-t)/(2*r+1)
intervals=[(t+(2*i+1)*step,t+(2*i+2)*step) for i in range(r)]
assert all(t<a<b<u for a,b in intervals)
assert all(intervals[i][1]<intervals[i+1][0] for i in range(r-1))
assert sum(a for a,b in intervals)-sum(a for a,b in intervals[-3:])>F(5977,10000)
assert sum(b for a,b in intervals)<F(5978,10000)
s=sum((-1)**(r-k)*comb(r,k) for k in range(4))
assert s==-comb(r-1,3)
print('intervals',r,'PASS')
print('lo<hi gap',hi-lo)
print('upper r-4 gap',F(5977,10000)-(r-4)*hi)
print('signed top4',s)
```

## 4. Stop rule and terminal delta

The real unchanged consumer is modeHighRemainderAbove 0 C at N/log^17 N. The previously derived low projection shortcut and the clustered S22 payment remain mathematical, uncompiled. This round establishes a nonempty actual support family outside both the ordinary Medium gate and the paid clustered family, with positive limiting harmonic lower mass, and an exact negative result for raw top-rank algebraic parity cancellation. It does not close an additional analytic obligation. No new Lean source or certificate table. Slava SSE 429, P1 session terminated; local container has no lean executable. Main skill read; supporting references previously unavailable. No G19/Full87 rebuild. New accepted Lean/F/S1 nodes 0/0/0, new certified numerical coverage 0. No new hypotheses or alternative arithmetic target. Stop treating clustering/positive harmonic estimates or bare rank alternation as global solutions. Next necessary attempt must bound the original joint signed arithmetic average, for example inspect the genuine off-diagonal correlation after divisor switching without dropping the actual physical coefficient and all owner masks; if no source-level proof of that correlation is found, retain OPEN and explicitly record the missing analytic input rather than enlarging scope or repeating audits.
