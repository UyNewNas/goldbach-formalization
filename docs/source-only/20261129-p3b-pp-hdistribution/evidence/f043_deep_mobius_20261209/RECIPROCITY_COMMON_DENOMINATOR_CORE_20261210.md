# F043 — common-denominator reciprocal pair, one Bezout relation

Baseline c2d19309dabe84901646ea74de19eccc5e9edccc, S1 b=3/4, frozen S2/F041/F043 unchanged. Same locked occupied row and original signed second moment. No new classical input or coverage claim. Stop stacking uncompiled smoothing wrappers; this is the actual missing reciprocal pair arithmetic, with a deliberately distinct Init-only compiler probe.

For B=cmn, B'=cmn', L=lcm(B,B'), set x=L/B and y=L/B'. If gcd(q,L)=1, choose t,j integers with qt=1+Lj, e.g. t=inverse q mod L, j=(qt-1)/L. Then B*(-xj)=B'*(-yj)=1-qt, so -xj,-yj are directly the respective inverse representatives modulo q. For any signed A=Nk, C=A(x-y), their pair exponent is -Cj, and L*(-Cj)=C-qCt. Dividing by Lq proves the exact desired phase e_q(A(inv B-inv B'))=e_L(-Ct)e(C/(Lq)). This eliminates separately proving individual additive reciprocity and the restriction of two inverse residues from L. No issue for nonunit A or nonsquarefree L, since only gcd(q,L)=1 is required. Existing L=cmg a b and C=A(b-a) remain identical. The previous zero gcd term, variation and ordinary Weil budget stay unchanged.

Reused actual Part3CompletedReciprocalWeil.lean blob 43c2ce0883694f1c5230de154be551c4a8d64589, reciprocalPhase_nat_eq_fourier, norm_completeKloosterman_le_divisor_weight (private), completeKloosterman_zero_left_norm_le_gcd. Need still bind integer identity to ZMod inverse and exponential phase then prove sharp reciprocal prefix and modulus second moment; no formal acceptance of that analytic step. Prior Fourier and boundary candidates remain unaccepted.

Actual finite regression executed in local container, Python3 Fraction seed4381:
PASS 5324 pair reciprocity identities; 2642 negative frequencies; 4971 nonsquarefree common moduli.
```python
from fractions import Fraction as F
from math import gcd,lcm
from random import Random
r=Random(4381); count=0; neg=0; nonsq=0
for _ in range(18000):
    m=r.randint(1,30); n=r.randint(1,75); nn=r.randint(1,75); c=r.randint(1,9); q=r.randint(2,150); A=r.randint(-5000,5000)
    if n==nn or not A: continue
    B=c*m*n; Bp=c*m*nn; L=lcm(B,Bp)
    if gcd(q,L)!=1: continue
    x=L//B; y=L//Bp; t=pow(q,-1,L) if L>1 else 0; j=(q*t-1)//L
    C=A*(x-y)
    assert q*t==1+L*j
    assert B*(-x*j)==Bp*(-y*j)==1-q*t
    assert ((-x*j)-pow(B,-1,q))%q==0
    assert ((-y*j)-pow(Bp,-1,q))%q==0
    assert L*(-C*j)==C-q*C*t
    assert (F(A*(pow(B,-1,q)-pow(Bp,-1,q)),q)+F(C*t,L)-F(C,L*q)).denominator==1
    count+=1; neg+=A<0; nonsq+=any(L%(p*p)==0 for p in range(2,20))
print('PASS',count,'pair reciprocity identities;',neg,'negative frequencies;',nonsq,'nonsquarefree common moduli')
```
Synthetic exact arithmetic only; not actual Full87 coverage.

Cache check: alternate Workspace Compile returned HTTP429 at system_info, no compatibility confirmation. Main read-only diagnostic task 3bafded86acc4968a1ba05c5a29c5e29 succeeded exit0, 818GiB free, 18565MiB available, /tmp tmpfs 512MiB, workspace and Lean ext4. Existing parent path and direct object found; one direct object dd read elapsed 0.00s. This does not establish transitive cache health; no migration, no rebuild or other task cancellation. Existing Mathlib-heavy stop remains. New task b4cdab52ac0045c49b74ea3b102b76ba uses unset LEAN_PATH and import Init only, one actual integer ancestor rather than another Mathlib-heavy retry. Command timeout20s lean -DElab.async=false -DwarningAsError=true -o ReciprocalCommonDenominator.olean -i ReciprocalCommonDenominator.ilean ReciprocalCommonDenominator.lean. State at receipt {"task_id":"b4cdab52ac0045c49b74ea3b102b76ba","state":"failed","cwd":"/workspace","timeout_seconds":30,"cpus":1,"memory_mib":1500,"created":1796878346.6605968,"started":1796878406.7922862,"ended":1796878414.8279052,"exit_code":1,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-reciprocity-integer-core-20261210.qzX863
ReciprocalCommonDenominator.lean:24:54: error: This simp argument is unused:
  Int.neg_mul

Hint: Omit it from the simp argument list.
  [apply] simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_assoc]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
ReciprocalCommonDenominator.lean:32:47: error: This simp argument is unused:
  Int.mul_left_comm

Hint: Omit it from the simp argument list.
  [apply] simp only [Int.mul_neg, Int.mul_assoc, Int.mul_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
ReciprocalCommonDenominator.lean:36:34: error: This simp argument is unused:
  Int.mul_left_comm

Hint: Omit it from the simp argument list.
  [apply] simp only [Int.mul_assoc, Int.mul_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_int' depends on axioms: [propext, Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 20s lean -DElab.async=false -DwarningAsError=true -o ReciprocalCommonDenominator.olean -i ReciprocalCommonDenominator.ilean ReciprocalCommonDenominator.lean"
	User time (seconds): 1.35
	System time (seconds): 6.25
	Percent of CPU this job got: 95%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:07.99
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 472996
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 51
	Minor (reclaiming a frame) page faults: 14863
	Voluntary context switches: 124
	Involuntary context switches: 52
	Swaps: 0
	File system inputs: 8232
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```
Source submitted:
```lean
import Init

namespace ImbalancedChen.Part3

/-- The same common-denominator Bezout relation supplies both inverses
modulo q and the pair's reciprocal phase numerator. Here B*x = B'*y = L
and q*t = 1+L*j. The chosen inverses are -x*j and -y*j. -/
theorem reciprocal_pair_common_denominator_int
    (q L t j B B' x y A : Int)
    (ht : q*t = 1+L*j)
    (hx : B*x = L) (hy : B'*y = L) :
    B * (-(x*j)) = 1-q*t ∧
    B' * (-(y*j)) = 1-q*t ∧
    A * (-(x*j) - -(y*j)) = -(A*(x-y)*j) ∧
    L * (-(A*(x-y)*j)) = A*(x-y) - q*(A*(x-y)*t) := by
  have hj : 1-q*t = -(L*j) := by
    rw [ht]
    omega
  have h1 : B * (-(x*j)) = 1-q*t := by
    rw [hj, Int.mul_neg, ← Int.mul_assoc, hx]
  have h2 : B' * (-(y*j)) = 1-q*t := by
    rw [hj, Int.mul_neg, ← Int.mul_assoc, hy]
  have h3 : A * (-(x*j) - -(y*j)) = -(A*(x-y)*j) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc]
    omega
  have h4 : L * (-(A*(x-y)*j)) = A*(x-y) - q*(A*(x-y)*t) := by
    let C := A*(x-y)
    change L * (-(C*j)) = C - q*(C*t)
    have hL : -(L*j) = 1-q*t := hj.symm
    calc
      _ = C * (-(L*j)) := by
        simp only [Int.mul_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = C * (1-q*t) := by rw [hL]
      _ = C - q*(C*t) := by
        rw [Int.mul_sub, Int.mul_one]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  exact ⟨h1,h2,h3,h4⟩

end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.reciprocal_pair_common_denominator_int
```
No acceptance claimed until actual strict result and kernel check. No new root premise: ht/hx/hy are exact arithmetic relations to be derived from actual lcm and gcd in consumer. The archived scratch is not a production import. If Init-only also times out, stop rather than another retry; if actual error, repair exact diagnostic. No new S1/frozen formula closures or certified finite coverage. A/C/G19 untouched. Main skill reread; supporting reference previously unavailable. F041/F043 OPEN.