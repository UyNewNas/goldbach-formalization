# F043 — sharp reciprocal prefix with its actual zero mode
Baseline eeacd76fb684bafc4894d67a5934920b889bb1fd; source 86dba39de24322b32cceaca5d3fa9afc9fce1bd7, blob 368b72e37e3ac2019d65555307d8b080f63de0d9. S1 b=3/4, frozen S2/F041/F043 unchanged. Source-only, not Lean accepted. Same locked row and modulus second moment.

This is the actual missing sharp reciprocal prefix estimate, not another smoothing or arithmetic wrapper. The existing P3BSharpTwoLongCompletion (source-only subtree) already has private sharpCoeff_eq_sum, intervalResidues_eq_centered_add, divisorWeight, sum_sharpCoeff_norm_mul_divisorWeight_le (lines 169–202). Use these exact existing suppliers rather than proving a second interval Fourier inversion or harmonic estimate. Original Part3CompletedReciprocalWeil.lean blob 43c2ce0883694f1c5230de154be551c4a8d64589 provides private norm_completeKloosterman_le_divisor_weight and public completeKloosterman_zero_left_norm_le_gcd. Definition unfold pattern verified from dyadicReciprocalSum_sub_zero_eq_tsum (lines 231–250). Imported external source file paths queried from repository returned 404; not needed for deriving this candidate from the original in-repository use pattern; no claim of fresh compilation of dependency.

For modulus L>=2 and signed C, right-closed interval (l,u], write c_r=sharpCoeff L l u r, P(z)=reciprocalPhase L C z. Group actual integers into residues using longResidueMass, then Fourier inversion using intervalResidues_eq_centered_add. The exact sum is sum_{r!=0} c_r completeKloosterman L r C + c_0 completeKloosterman L 0 C, where c_0=(u-l)_+/L. Existing weighted harmonic bound is sum_{r!=0} |c_r| divisorWeight(L,r.val) <= tau(L)*2(1+log L), and the original ordinary Weil supplier costs tau(L)*sqrt(L)*divisorWeight(L,r.val). Ramanujan zero mode bounded by gcd(L,|C|). Thus new candidate ImbalancedChen.Part3.norm_reciprocal_Ioc_le bounds the literal prefix by
  2 tau(L)^2 sqrt(L)(1+log L) + ((u-l)_+/L) gcd(L,|C|).
Uniform including reversed/empty intervals and length exceeding modulus; no additional complete-period factor in nonzero terms. In actual application L=cm lcm(n,n') >=2 for n!=n' positive, and the prefix length <=O(Q). Still need the common-denominator-to-ZMod phase bridge and original Abel variation and gcd pair sum inside modulus second moment. No new classical theorem. Prior F043 local row estimate and all uncompiled smoothing candidates preserved. No new compile submitted because Mathlib-heavy read blocker unchanged.

Actual local Python numerical regression (seed4391), exit0: PASS 160 prefixes; 107 longer than modulus; 34 empty; maximum DFT identity error 5.742024386317997e-14. Tested full cyclic Fourier reconstruction, zero coefficient, Ramanujan gcd inequality, weighted harmonic inequality and final bound. Floating point complex arithmetic, numerical sanity only, not exact Fourier certification, not Full87 or Lean coverage. Reproduction:
```python
from math import gcd,sqrt,log,pi
from cmath import exp
from random import Random
r=Random(4391); cases=long=empty=0; maxerr=0.
for _ in range(160):
 q=r.randint(2,48); a=r.randint(-500,500); l=r.randint(0,100); u=max(0,l+r.randint(-10,4*q)); length=max(0,u-l)
 P=[exp(2j*pi*(a*pow(z,-1,q)%q)/q) if gcd(z,q)==1 else 0j for z in range(q)]
 counts=[sum(n%q==z for n in range(l+1,u+1)) for z in range(q)]
 c=[sum(counts[z]*exp(-2j*pi*(k*z%q)/q) for z in range(q))/q for k in range(q)]
 K=[sum(exp(2j*pi*(k*z%q)/q)*P[z] for z in range(q)) for k in range(q)]
 actual=sum(P[n%q] for n in range(l+1,u+1)); full=sum(c[k]*K[k] for k in range(q)); err=abs(actual-full); maxerr=max(maxerr,err)
 assert err<1e-8 and abs(c[0]-length/q)<1e-9 and abs(K[0])<=gcd(q,abs(a))+1e-8
 d=[v for v in range(1,q+1) if q%v==0]; W=lambda k:sum(v for v in d if k%v==0)
 assert sum(abs(c[k])*W(k) for k in range(1,q))<=len(d)*2*(1+log(q))+1e-8
 B=2*len(d)**2*sqrt(q)*(1+log(q))+length/q*gcd(q,abs(a)); assert abs(actual)<=B+1e-8
 cases+=1; long+=length>q; empty+=length==0
print('PASS',cases,'prefixes;',long,'longer than modulus;',empty,'empty; maximum DFT identity error',maxerr)
```
Prior strict Init-only integer core task b00ed03ffab04065aaac962df818d4ce state {"task_id":"b00ed03ffab04065aaac962df818d4ce","state":"queued","cwd":"/workspace","timeout_seconds":30,"cpus":1,"memory_mib":1500,"created":1796878470.3051379,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0}.
```
(no output yet)
```
No independent checker queued before strict success. Prior first elaboration with three lint errors is not accepted. New candidate readback no forbidden proof tokens, no axiom audit. Terminal delta: S1 hUpper/F043 | actual reciprocal prefix in modulus second moment | before missing sharp completion adapter, integer core strict pending | reuse original sharp DFT and weighted harmonic, ordinary Weil and Ramanujan gcd | after one necessary source candidate, 160 numerical sanity tests, no new accepted proof | certified finite coverage 0, S1/frozen closures 0 | next obtain existing strict task then independent kernel, bind actual ZMod phase, validate sharp prefix candidate on healthy worker | F041/F043 OPEN, no scope or A/C/G19 changes. Main skill reread.