# F043 — singleton ratio fibres prevent a power saving from short Möbius collision cancellation alone

Baseline 8b4e324a516d06fb8e9adf4d503dcaa838cd93cc. S1 b=3/4; frozen F041/F043 and S2 unchanged. A lower bound on an intermediate energy of the previous sufficient CRT route, NOT a lower bound on the original signed discrepancy, NOT a new paid slice. No new classical input, source wrapper or compiler task.

## Exact scope and source

Same .12 occupied row, fixed dense raw .5977--.5978 family, and local ordinary interval completion of JOINT_SHORT_FOURIER_RATIO_CRT_BUDGET_20261210.md. Checked P3BActualMediumRoleProfile.lean (blob f95e5de6e952e121bd1eb377fd9a5cf06a7c2a9c): roleCarrier is Ioc M (2M) filtered by n<=y for Mobius, roleProfile is 1 for Mobius, roleCoefficient uses roughMoebiusSlot; P3BActualMediumAuxiliarySW.attachRole multiplies this by the literal n^(i*t), and attachRole_alphaCarrier identifies the carrier. P3BActualNormalizedOccurrences.normalizedOccurrenceFactor_mul_mellin_eq_attachRole_alpha (blob 0cebfde5f71a643dadb48f507c21b22f2bd0b9ef) is the existing selected-slot binding. Thus for any prime m in (M,2M] above chart rough cutoff and inside the original Mobius cutoff y, the actual short coefficient has norm 1. In the .12 witness the first coordinate has exponent .44, so its original cubic Mobius cutoff has exponent .44/3>.12; the whole dyadic slot is below y eventually, as in the occupied-row construction. Chart rough cutoff is N^o(1); all q factors of this particular family have exponents near .5978/32768, far below .12. Hence such primes m are q-units. The original prime SW specialization at modulus 1 yields #primes in (M,2M] >> M/log M (use existing manuscript input, no new prime theorem).

Consider the divisor-pair (1,1) term of the original Brun upper expansion and a right-closed v interval J of length L comparable to Y up to polylog factors, with Y=N^(.56+o(1)). This is a local completion constituent, not the full weighted Abel/Brun combination. Such intervals are geometrically permitted on the witness: for n in a fixed interior part of (X,2X] and v in an interior part of (Y,2Y] with X Y<n v<2 X Y, the literal owner of lower endpoint X Y contains the rectangle; retained polylogarithmic n subdivisions admit a v interval of length comparable to Y. The proof of the energy obstruction needs only this local interval length, not that every Abel prefix has it or that its coefficient in the final aggregate is nonzero. All other actual moduli and weights unchanged.

## Singleton fibres in the exact signed A(t), not just B(t)

Let d(k)=q^-1 sum_{v in J} e_q(-k v), K0=q/L and K=floor(K0/16). For N large K is positive, K0=N^(.0378+o(1)) at the upper exponent .5978. On K<=k<2K, rotate by the phase at the first endpoint of J: the phase arc has length <=2 pi k L/q <=pi/4. Thus |d(k)|>=L/(2q)=1/(2K0), using real part >=1/2 on that arc. This remains true for translated intervals. Also 2K<M and 8KM<q eventually, since exponent .0378+.12=.1578<.5977.

Let A(t)=sum_{k/m=t mod q} a(m)d(k) over this block and the actual short carrier; a(m) is the literal normalized rough Mobius coefficient including Mellin phase. If m is one of the above primes and k in the block, gcd(k,m)=1. Any other (m',k') with the same ratio modulo q has k m'-k' m divisible by q. Its absolute size is <8KM<q, so k m'=k' m as integers. Primality and k<m imply m|m'. As M<m,m'<=2M, this forces m'=m and k'=k. This proof includes possible composite competitors and arbitrary signs/zeros on their weights. Each prime pair therefore has a singleton fibre, and different prime pairs give different t. On such t, |A(t)|=|d(k)| exactly, regardless of the sign or Mellin phase of a(m).

Consequently the actual signed collision energy satisfies
 D_A=sum_t |A(t)|^2 >= (#primes in (M,2M]) K/(4K0^2)
       >> M/(K0 log M).
The previous nonnegative upper energy bound D_B<<M/K0*log^C N is therefore power-sharp for this constituent: no uniform fixed positive power saving in D_A can be obtained merely by replacing B with A and invoking Mobius sign cancellation inside these fibres. This lower bound does NOT concern the signed sum over t against reciprocal phases, the total Fourier sum, or the sum over q. It does not rule out cancellation across fibres, frequencies, Abel/Brun terms or moduli, or a different Cauchy inequality.

## Consequence for the previous sufficient CRT budget

At ideal exponents theta=.5978, x=.32, s=.12, y=.56, write a=log_N q1. The previous diagonal budget is N^(2x+s-(theta-y)+a+o(1)) = N^(.7222+a+o(1)) in the squared bound, before summing q. A pure triangle over q<=N^theta requires the squared pointwise exponent <2(1-theta)=.8044. Without improving this diagonal mechanism one must choose a<.0822. At a=.0822 the earlier off-diagonal majorant exponent x+2s+(theta-a)/2 is .8178. Thus for this route with this diagonal term and modulus triangle unchanged the off-diagonal squared-bound exponent would need a genuine saving >.0134 (equivalently >.0067 after square root at this boundary). At any strictly smaller a the required off-diagonal saving is larger. This is a requirement for the stated sufficient upper-budget strategy, not a necessary condition on the original theorem. The singleton lower bound alone does not give a lower bound on the Cauchy inequality's full right side after signed cross-term cancellation, or prove the actual spectral discrepancy is large.

## Executed local finite check

Python 3 with Fraction, seed 4321, exact modular arithmetic. Actual exit 0:
 PASS 120 cases; 5034 singleton prime-ratio fibers
 critical squared exponent 2011/2500 maximum q1 exponent 411/5000 offdiagonal exponent excess 67/5000 after square root 67/10000

```python
from fractions import Fraction as F
from math import gcd
from collections import defaultdict
from random import Random
from sympy import primerange
rng=Random(4321)
cases=single=0
for _ in range(120):
 M=rng.randint(12,100); K=rng.randint(1,max(1,M//8)); q=rng.randint(8*K*M+1,16*K*M+1)
 fibers=defaultdict(list)
 for m in range(M+1,2*M+1):
  if gcd(m,q)>1:continue
  for k in range(K,2*K):
   fibers[k*pow(m,-1,q)%q].append((m,k))
 for m in primerange(M+1,2*M+1):
  if gcd(m,q)>1:continue
  for k in range(K,2*K):
   assert k<m and gcd(m,k)==1
   assert fibers[k*pow(m,-1,q)%q]==[(m,k)]
   single+=1
 cases+=1
s,x,y,t=map(F,['.12','.32','.56','.5978'])
crit=2*(1-t); d0=2*x+s-(t-y); o0=x+2*s+t/2
amax=crit-d0; gap=o0-amax/2-crit
assert amax==F(411,5000) and gap==F(67,5000)
print('PASS',cases,'cases;',single,'singleton prime-ratio fibers')
print('critical squared exponent',crit,'maximum q1 exponent',amax,'offdiagonal exponent excess',gap,'after square root',gap/2)
```

This checks finite singleton combinatorics and exponent arithmetic; it is not a numerical test of complex Fourier amplitudes, actual Full87 coverage, prime asymptotics or Lean acceptance.

## Terminal delta and stop

S1 hUpper | F043 local .12 row upper low-gcd signed oscillation | original full projection consumer / active algebraic remainder | missing bound unchanged | reused original selected role, normalized profile, prime SW, joint ratio identity | new source-level obstacle: even actual signed fibre energy contains singleton prime contributions with power-sharp scale; precise .0134 off-diagonal budget if retaining diagonal and modulus triangle | new paid slice 0, accepted Lean declarations 0, certified finite coverage 0, F/S1 closures 0 | root OPEN. Stop attempts to save the required exponent by intra-fibre Mobius signs alone. Earlier full Brun gap payment and accepted even-band theorem preserved. Do not generate a Lean module for this research obstruction or keep partitioning the same ratio energy. Next choose genuine signed cross-fibre/modulus cancellation if an original supplier applies; otherwise return to independently necessary F041 same-family actual oldspace/trace applicability rather than manufacture another local bound. No new external inputs, no new compiler task after import blocker, no A/C/G19 changes. Supporting skill references previously unavailable.
