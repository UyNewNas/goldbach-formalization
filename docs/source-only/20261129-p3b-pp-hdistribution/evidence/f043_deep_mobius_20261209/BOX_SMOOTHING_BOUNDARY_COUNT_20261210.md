# F043 — finite endpoint count on the original physical discrepancy

Baseline 469c301dfe74bfac9e616c4a4ffb3ba43adc1b40, new source b833184bdb26587972a7b0287a7538a4df651da3, blob a97669fbf92fd42ea4bcac80e74221798300c5bc. S1 b=3/4, frozen F041/F043/S2 unchanged. Source-only/uncompiled; no new external input, no expanded row scope.

Reuse original Part3TwoLongSmooth.twoLongProductSignedError and Part3TwoLongBrunComparison.twoLongProductError_eq_sum_kernel (blob 578900eb23e4f349ae235c759bd6701d1b6d778e). New source declaration ImbalancedChen.Part3.twoLongProductSignedError_boundary_norm_le, with two private counting steps only, uses exactly this signed kernel. A is the actual short image under fixed positive Brun multiplier c (card preserved, original weights carried through), S positive first long carrier and T endpoint Ioc of length h. All coefficients alpha, f, rho norm<=1. D is a finite bound for divisor counts of the actual nonzero differences max(x,N)-min(x,N), not a new external asymptotic input or replacement for the actual consumer. For x!=N, q|difference follows directly from Nat.mod_add_div on both x,N, then Nat.mul_sub, with no zero difference divisor count. For x=N, n|N, and given m,n positive, v is unique by Nat.mul_left_cancel. Count <= |A|tau(N). No need tau(N)^2 fibre or extra general ordered-factor counting theorem. Exact finite discrepancy estimate:
 |E| <= |A||S||T|(D + sum_{q in Q}1/phi(q)) + |A|tau(N)|Q|.
Proof by the original kernel triangle inequality, reorder finite sums, apply exact divisor subset and target count. This is sufficient for the two endpoint intervals in the existing BoxSmoothedSignedBoundaryCandidate.lean; average normalizes H and no new H factor.

Reuse of primitive mean: actual Part3E4PrimitiveMeanAssembly.lean blob 7074b7476a1dd118978aeb81bcdc0312cb35f05e, theorem sum_twoLongJointMean_brunGap_smooth_le lines 178 onward uses sum_fouvryTau_div_totient_le_real and fouvryTau_pow_le. For positive q, 1<=tau(q) (1 is a divisor); take the original sum_fouvryTau_div_totient_le_real at index 2, using fouvryTau_two, Q subset Ioc 0 R, R>=1 and Nat.floor_natCast, to bound sum_Q 1/phi(q) by (1+log R)^4. No prime theorem or independent approximated mean. This application is identified at source level; not newly elaborated. D must be supplied by original uniform divisor subpower bound on actual positive differences of size <=N^(1+o(1)); no claim of a new formal asymptotic estimate.

Actual fixed uniform row from e76881f: s<=.121,x<=.321,H=floor N^.54, Q cap N^.6. Non-target endpoint and mean exponent .982+o(1); target term .721+o(1) rather than a complete three-factor count. Both below 1. This simplifies the finite count proof while remaining sufficient. No new coverage credit for already paid mathematical boundary.

Executed local Python3 exact Fraction regression, seed4372, exit0:
 PASS 240 signed finite cases; 21 target-product triples; 5307 non-target triples
 boundary 491/500 diagonal 721/1000

Reproduction:
```python
from fractions import Fraction as F
from random import Random
from math import gcd,isqrt
r=Random(4372)
def tau(n):
 assert n>0
 return sum(1+(d*d!=n) for d in range(1,isqrt(n)+1) if n%d==0)
checks=zero=nonzero=0
for i in range(240):
 N=r.randrange(2,160); c=r.randrange(1,5)
 A=[c*m for m in range(1,r.randrange(2,7)) if r.randrange(4)]
 S=[n for n in range(1,r.randrange(2,9)) if r.randrange(4)]
 L=r.randrange(0,6); h=r.randrange(0,8); T=range(L+1,L+h+1)
 Q=[q for q in range(1,19) if gcd(q,N)==1 and r.randrange(3)]
 rho={q:F(r.randrange(-3,4),3) for q in Q}; aa={m:F(r.randrange(-3,4),3) for m in A}; ff={n:F(r.randrange(-3,4),3) for n in S}
 phi={q:sum(gcd(j,q)==1 for j in range(1,q+1)) for q in Q}
 triples=[(m,n,v) for m in A for n in S for v in T]; diag=0; D=0; exact=F(0)
 for m,n,v in triples:
  x=m*n*v
  count=sum((x-N)%q==0 for q in Q)
  if x==N:
   diag+=1; zero+=1; assert n and N%n==0
  else:
   d=tau(abs(x-N)); D=max(D,d); assert count<=d; nonzero+=1
  exact+=sum((rho[q]*aa[m]*ff[n]*(int((x-N)%q==0)-F(int(gcd(x,q)==1),phi[q])) for q in Q),F(0))
 assert diag<=len(A)*tau(N)
 B=F(len(triples))*(D+sum((F(1,phi[q]) for q in Q),F(0)))+len(Q)*len(A)*tau(N)
 assert abs(exact)<=B
 checks+=1
print('PASS',checks,'signed finite cases;',zero,'target-product triples;',nonzero,'non-target triples')
print('boundary',F('.121')+F('.321')+F('.54'),'diagonal',F('.60')+F('.121'))
```

Source readback no forbidden proof tokens; not a kernel audit. No compiler invocation in this round; previous minimal Mathlib import timeout and worker read blockage unchanged, so no duplicate attempts. No new accepted proof declarations, certified finite coverage, S1 or frozen formula closures. The main skill and theorem reuse skill reread; supporting terminal-control reference returned resource not found, recorded rather than claimed read. New mathematical dependency reduction is the single-divisor target count; no PaperLib development needed for this elementary count using existing Nat arithmetic. All source candidates remain unelaborated, possible tactic or API errors not diagnosed. Do not keep stacking uncompiled wrappers: next verify this finite bound, exact boundary identity and Fourier attenuation on compatible healthy worker/cache, or isolate actual necessary modulus reciprocity derivation if no compiler. Keep original Abel quantifier order and physical mean. No changes A/C/G19; F041/F043 OPEN.

Terminal delta: S1 hUpper | F043 locked owner endpoint | original twoLongProductSignedError -> box-average boundary correction -> actual ownerError_le_active_pool | before endpoint finite bound not implemented | reuse exact kernel, existing reciprocal-totient bound | after one uncompiled finite bound candidate and simpler diagonal exponent .721; 240 synthetic exact checks | new certified coverage 0 | remaining compile/kernel verification, uniform asymptotic supplier application, actual zero frequency and reciprocal second moment, consumer binding | root not closed.