# F043 — pay thin boundaries of the literal ancestor-frozen Rosser tests

Baseline a59094b1243afa9c65a629bd406f54ef662974e8. S1 b=3/4, frozen F041/F043 and S2 unchanged. This is a new mathematical payment on a specified slice of the ORIGINAL signed full mode, not a change to the keep/tag, physical cut, sieve policy, or new external theorem. No Lean acceptance. The generic switched (n,h) variance remains stopped; the F041 candidate files are unchanged.

## 1. Exact actual boundary and scope

Use DIRECT_FULL_PROJECTION_20261210.md: C=max(floor(sqrt(N)/log(N)^2097177),floor(N^(191/384))), Q=floor(N^(3/5)), P=17. For fixed actual row and owner the original physical sum above C is a single signed coefficient of modulus at most 1 per positive squarefree physical q<=Q, with the same active support, owner/cell/eligibility/unit and target-coprime masks. Reuse the exact owner pool and the original full product coefficient A_d(x), supported in [1,Y], Y=ceil(8192 exp(width) N).

Read OrdinaryRosserFirstExitPolicy.ordinaryRosserPrefixAdmissible, RosserShortPrefixAdmissibility (explicit strict product and cubic parity tests), FrozenRosserPolicy.ancestorFrozenPolicy and rosserAncestor_cons, and P3BOriginalFull87FallbackWitness.keeps_cluster_prefix. In decreasing order p_1>...>p_r>w=N^omega of the original rough part of q=a*prod p_i, the ordinary tests are comparisons of the prefix product prod_{j<=i} p_j with the applicable level R, or the cubic quantity (prod_{j<i} p_j)*p_i^3 with R at a parity-selected rank. On a continuation whose level is frozen by an ancestor of rank k<i, the actual R is a function of that earlier ancestor and N, not p_i. In particular the original no-eighth-action inherited sixth continuation, exposed by no_action_inherits and splice6/frozenParityRosserPolicy in keeps_cluster_prefix, uses the actual complete6 level of the sixth ancestor for the later ordinary tests. We pay the late ordinary tests (i>6) on that branch. We do NOT assert that all Full87 paths use that branch, that an action-selected eighth level is independent of its tested primes, or that every earlier cubic test evaluated at a later level can use this argument. For an inherited test at rank j<=k the proof does not apply unless its actual level is separately known independent of the varied prime. The finite-rank count r<=3/(5*omega) follows solely from p_i>w and q<=Q. omega(delta)>0 fixed before N; no need for a uniform bound as delta tends to zero.

Fix eta=(log N)^(-B), B a fixed positive integer. A boundary incidence is a positive squarefree q in the original scope for which one of these literal late tests has
    R/(1+eta) <= (prod_{j<i} p_j) * p_i^e <= R*(1+eta),   e=1 or 3.
Use the union of these incidences, not a multiplicity in the signed sum. No need for the level R to take only finitely many possible values. It may vary arbitrarily with the earlier ancestor and N. For any additional original tests that are independently verified to have this same dependence, the same estimate applies; no assertion of a full Full87 wall classification. Original cut q>C and the physical cap remain unchanged. Bound the original sum ON this slice; the remaining sum uses its exact complement, not a smoothed replacement of the theorem.

## 2. Reciprocal mass without a rank-sized logarithmic cost

Fix the varied rank i and power e. Delete p_i from the physical modulus, writing q=c*p_i. The cofactor c uniquely determines every other rough prime and the small factor, because q is squarefree and rough primes are separated by w. For fixed insertion rank i the ancestor and all preceding primes are fixed by c. Consequently the boundary inequality puts p_i^e in a positive multiplicative interval of endpoint ratio (1+eta)^2, or p_i in an interval of ratio (1+eta)^(2/e)<= (1+eta)^2. Intersect with p_i>w, the original ordering, q<=Q, and all original masks (dropping restrictions can only increase the positive majorant). Even counting ALL integers in this clipped interval, if its lower endpoint is T>=w and eta<=1,
    sum_{p_i allowed} 1/p_i <= (3 eta T + 1)/T <= 3 eta+1/w.
This follows from at most interval length+1 integers and (1+eta)^2-1<=3eta. Empty intervals give zero. Insertion at a fixed rank is injectively recovered from (c,p_i), even if c contains small primes. Therefore
    sum_{q in boundary(i,e)} 1/q <= (3 eta+1/w) * sum_{c<=Q}1/c.
This bound is independent of the actual values or number of ancestor levels. Union over the at most 2r fixed tests, and any fixed finite original branch choices, gives
    H_boundary := sum_{q in boundary}1/q << (eta+w^-1)*log N.
No prime number theorem, short-prime-interval estimate or new input. The exact same counting covers an individual prime-label boundary at a fixed threshold, and a full physical product boundary if one rough prime is varied and the cutoff is independent of it. These are optional applications of the inequality, NOT counted as new completed nodes or a proof of all history masks.

## 3. Pay the ORIGINAL full signed discrepancy

Use the already derived rough coefficient moments of ROUGH_CLUSTER_22_PAYMENT_20261210.md, not a new shifted-divisor theorem. With L=log N and l=log log N, uniformly in each actual owner,
    sum_{x<=Y} |A_d(x)|^4 << N*l^J4,
    sum_{x<=Y} |A_d(x)| << N*l^J1.
Here the fixed J1,J4 may be huge; no numerical threshold or table is claimed. The moments follow from actual rough support, |A_d|<=d12 and d12^4<=d20736.

For x!=N put Bdry(x)=#{q in boundary:q divides |x-N|}. Then
    sum Bdry << N*H_boundary,
    sum Bdry^2 << N*L^3
by nonzero multiple counting and Bdry<=tau(|x-N|), tau^2<=d4. At x=N use the existing separate O(N^.7) payment from q<=N^.6 and divisor subpower; never evaluate tau(0).

Two Cauchy-Schwarz inequalities (first with Bdry^(1/2), then with |A_d|^2 and Bdry) yield
    sum_{x!=N}|A_d(x)| Bdry(x)
     <= (sum Bdry)^(1/2) * (sum |A_d|^4)^(1/4) * (sum Bdry^2)^(1/4)
     << N*L^(5/4)*(eta+w^-1)^(1/2)*l^(J4/4).
For the exact coprime mean, use q/phi(q)<<l^J0 as established in ROUGH_CLUSTER_22_PAYMENT:
    sum_x |A_d(x)| * sum_{q in boundary}1/phi(q)
       << N*L*(eta+w^-1)*l^(J0+J1).
All masks stay in the signed expression and are dropped only in the absolute upper bound. The full nonprincipal projection at conductor cutoff zero equals the original centered product discrepancy for N-coprime q, and vanishes for noncoprime N. Since w=N^omega, for every fixed owner accuracy A choose B=2A+8 (before N and the actual row). Both displayed bounds and the x=N term are O_A(N/L^A). In particular A=19 gives B=46. The congruence exponent for eta alone is 5/4-46/2=-87/4, giving a fixed reserve beyond 19 for any fixed power of l. By the original owner count <=13, scalar <=36 L^2, and ownerError_le_active_pool with the exact boundary indicator and q>C, this pays the original signed boundary slice at O(N/L^17).

This is an absolute subfamily bound on the actual full mode, not a Cauchy variance surrogate. It requires no new classical field and retains the exact original coefficient even at the boundary. It does NOT prove an occupied actual modulus exists in this thin slice for each N, or that its removal makes every remaining physical box regular. In particular a fixed exponent box of width tau has multiplicative width N^tau, not eta. The bound cannot pay all of a cell just because it intersects a wall. Refinement or smoothing only helps if all changed values are confined to the proven thin strips. No change to frozen density or actual keep/tag is authorized.

## 4. Exact finite check actually executed

Local Python 3, Fraction arithmetic, seed 4390. Actual exit 0:
    PASS 70 cases; 120 boundary incidences
Synthetic squarefree positive moduli, arbitrary cofactor-dependent thresholds, insertion rank 1..3, e=1 or 3. This tests the injection and exact harmonic majorant, not actual Full87 retention, asymptotics, or Lean acceptance. Reproduce:

```python
from fractions import Fraction as F
from sympy import factorint
from collections import defaultdict
from random import Random
r=Random(4390); cases=hits=0
for _ in range(70):
    Q=r.randrange(200,1800); w=r.choice([2,3,5,7])
    eta=F(1,r.randrange(5,60)); rank=r.randrange(1,4)
    e=r.choice([1,3]); seed=r.randrange(1,100)
    H=defaultdict(set)
    for q in range(2,Q+1):
        fac=factorint(q)
        if any(v!=1 for v in fac.values()):continue
        ps=sorted((int(p) for p in fac if p>w),reverse=True)
        if len(ps)<rank:continue
        p=ps[rank-1]; c=q//p
        threshold=F(w**e*(1+((c*seed+rank)%17)),1)
        if threshold/(1+eta)<=p**e<=threshold*(1+eta):
            H[c].add(p);hits+=1
    bound=3*eta+F(1,w)
    for c,ps in H.items():
        assert sum((F(1,p) for p in ps),F(0))<=bound
    assert sum((F(1,c*p) for c,ps in H.items() for p in ps),F(0))<=bound*sum((F(1,c) for c in range(1,Q+1)),F(0))
    cases+=1
print('PASS',cases,'cases;',hits,'boundary incidences')
```

## 5. Terminal delta

One new mathematical payment of original ancestor-frozen late-test thin boundary slice. No new estimate for the interior signed correlation, actual F041 same-family instance or matching density. New Lean declarations/compiled/kernel checks 0/0/0, new numerical certificate coverage 0, F closures 0, S1 closure 0. Slava HTTP 404; P1 session terminated; P2/P3/P4/backup Cloud HTTP 429 on this turn. Main skill read; supporting references unavailable in earlier attempts. No new candidate code, no cache rebuild, no G19, no other mainline changes. The earlier diagonal/sparse cluster payments are reused, not re-counted. Next necessary analytic step: the original signed interior sum after these exact payments, retaining outer signs. Stop if only additional artificial partition/smoothing lemmas or generic positive estimates are available. F041/F043 remain OPEN.
