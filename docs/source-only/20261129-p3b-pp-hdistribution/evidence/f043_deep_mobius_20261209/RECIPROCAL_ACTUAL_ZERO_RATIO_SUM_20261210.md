# F043 — actual zero gcd ratio and aggregate candidate
Baseline d83bd9f8ba4e786de98bf2cbe9a56295a967f56a. S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Real consumer: zero term in ordinary reciprocal prefix in the actual modulus second moment. Reuse previously independently checked reciprocal_actual_pair_zero_gcd and reciprocal_pair_gcd_group_sum_le. Exact source be5457bfd093c0903861151415b48c49773e01fd, blob e933dd631e7e3290dcc257f846050a8861fd9b22, ReciprocalActualZeroGcdSum.lean. Only imports accepted group sum, its original closure. No new analytic inputs.
For positive d,n,n', let g=gcd(n,n'),a=n/g,b=n'/g,L=lcm(dn,dn'), D=max(a,b)-min(a,b). Ordered actual gcd divisor bound gives gcd(L,A D) divides (dg) gcd(a,A)gcd(b,A). Positivity of dg,a,b and both gcds implies numerator inequality; divide by L=(dg)ab and cancel dg. For reversed order use symmetry of gcd/lcm and interchange factors. The expression D is the natural absolute difference of reduced factors; later signed phase consumer must explicitly bind |C|=|Nk|D. No signed terms discarded. The pointwise ratio theorem reciprocal_actual_pair_zero_ratio_le is applied in reciprocal_actual_zero_gcd_sum_le to the literal positive pair cube, then use accepted group sum, resulting <= U*(sum_{1<=a<=U} gcd(a,A)/a)^2. Inclusion of diagonal only in nonnegative majorant. This completes the candidate finite gcd aggregate up to single harmonic supplier, not a bound on the whole second moment. U is original endpoint and A=|Nk|>U for the nonzero frequencies in locked row; still need checked harmonic bound. No new numerical coverage or change of row scope.
Task 48ff16bf8c864e168b9c06ea7c4b1763 state {"task_id":"48ff16bf8c864e168b9c06ea7c4b1763","state":"running","cwd":"/workspace","timeout_seconds":105,"cpus":2,"memory_mib":5000,"created":1796881797.6039357,"started":1796881875.7090018,"ended":null,"exit_code":null,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-actual-zero-sum-20261210.lzdQKa
/workspace/b-f043-gcd-group-sum-r2-20261210.eXFgQX/ReciprocalPairGcdGroupSum.olean: OK
PHASE_STRICT
ReciprocalActualZeroGcdSum.lean:45:50: error(lean.unknownIdentifier): Unknown identifier `mul_div_mul_left₀`
ReciprocalActualZeroGcdSum.lean:43:15: error: unsolved goals
d n n' A : ℕ
hd : 0 < d
hn : 0 < n
hn' : 0 < n'
u v : ℕ
hu : 0 < u
huv : u ≤ v
g : ℕ := u.gcd v
a : ℕ := u / g
b : ℕ := v / g
L : ℕ := (d * u).lcm (d * v)
left✝² : u.gcd v * (u / u.gcd v) = u
left✝¹ : u.gcd v * (v / u.gcd v) = v
left✝ : (u / u.gcd v).gcd (v / u.gcd v) = 1
hdiv :
  ((d * u).lcm (d * v)).gcd (A * (v / u.gcd v - u / u.gcd v)) ∣
    d * u.gcd v * ((u / u.gcd v).gcd A * (v / u.gcd v).gcd A)
hv : 0 < v
ha : 0 < a
hb : 0 < b
hk : 0 < d * g
hnum : L.gcd (A * (b - a)) ≤ d * g * (a.gcd A * b.gcd A)
hden : 0 ≤ ↑L
hL : L = d * g * (a * b)
⊢ ↑(d * g) * ↑(a.gcd A * b.gcd A) / (↑(d * g) * ↑(a * b)) = ↑(a.gcd A) / ↑a * (↑(b.gcd A) / ↑b)
'ImbalancedChen.Part3.reciprocal_actual_pair_zero_ratio_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 35s lean -DElab.async=false -DwarningAsError=true -o ReciprocalActualZeroGcdSum.olean -i ReciprocalActualZeroGcdSum.ilean ReciprocalActualZeroGcdSum.lean"
	User time (seconds): 1.10
	System time (seconds): 0.52
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.66
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1720268
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 125
	Minor (reclaiming a frame) page faults: 42519
	Voluntary context switches: 324
	Involuntary context switches: 13
	Swaps: 0
	File system inputs: 29704
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```
Targeted strict compile35s, independent leanchecker40s, reimport20s, total105s, 2cpu5000MiB; exact accepted group sum hash and new Git blob checked in task before elaboration. No heavy Fourier imports, no duplicate prior failures. Candidate not counted accepted unless actual strict/kernel receipt. Remaining: this normalization/sum acceptance, harmonic supplier, signed phase and prefix, Abel variation, actual second moment and real owner consumer. New S1/frozen closures 0, certified finite coverage 0. F041/F043 OPEN, no external input or A/C/G19 edits. Main skill reread.