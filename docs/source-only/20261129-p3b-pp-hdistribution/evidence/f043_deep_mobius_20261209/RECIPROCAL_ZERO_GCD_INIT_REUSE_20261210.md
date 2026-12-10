# F043 — zero-frequency reciprocal gcd bound using Init

S1 hUpper b=3/4, frozen S2/F041/F043 unchanged. Baseline c458b97ece6617f1d4bb0675c6f6bed0541721ae. Same actual occupied row and modulus second moment. No new external input. Phase compile task 7ba8f9fb8fd14e03b1b35f6998f2e6db: {"task_id":"7ba8f9fb8fd14e03b1b35f6998f2e6db","state":"failed","cwd":"/workspace","timeout_seconds":115,"cpus":2,"memory_mib":6000,"created":1796880317.095561,"started":1796880345.4467435,"ended":1796880400.8151062,"exit_code":124,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-reciprocal-phase-20261210.NHz05m
/workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq/ReciprocalZModBinding.olean: OK
PHASE_IMPORT_ONLY
Command exited with non-zero status 124
	Command being timed: "timeout 55s lean -DElab.async=false -DwarningAsError=true ImportOnly.lean"
	User time (seconds): 5.19
	System time (seconds): 48.48
	Percent of CPU this job got: 97%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:55.15
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1712528
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 2611
	Minor (reclaiming a frame) page faults: 57129
	Voluntary context switches: 2627
	Involuntary context switches: 77
	Swaps: 0
	File system inputs: 1490960
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 124

```
The phase failed during import-only, before theorem elaboration. No proof diagnostic and no candidate accepted. Preserve existing exact source 9dde9d4 and the two independently accepted arithmetic ancestors. Do not repeat unchanged import. In parallel the second moment's zero completion frequency requires a separate actual gcd inequality. This node can avoid ALL Mathlib imports. Pinned Lean4 62eed1db4d67327ec8120be05f1a1b0847d74561 src/Init/Data/Nat/Gcd.lean blob 6b3ac409cc1ed8775644c5c6a00a1a59f96fac2b: lines 139 gcd_mul_left, 193 gcd_dvd_gcd_mul_left_right, 323–328 gcd_sub_self_right/gcd_self_sub_right, 401 gcd_mul_left_dvd_mul_gcd, 426 gcd_mul_left_right_of_gcd_eq_one. All checked against actual source, no new general gcd proof or speculative API. Use original g=gcd(n,n'), a=n/g,b=n'/g, L=k*a*b with k=cmg, |C|=|A|*|b-a|. For a<=b and gcd(a,b)=1, gcd(a,b-a)=gcd(b,b-a)=1. Existing gcd cancellation yields gcd(a,|A|(b-a))=gcd(a,|A|) and similarly for b. Existing multiplicative gcd divisibility bounds gcd(ab,|C|) by product of those gcds in divisibility order. Existing scaling lemma gives gcd(kab,|C|) divides k*gcd(ab,|C|). Thus actual new declaration reciprocal_pair_zero_gcd_dvd proves the composed divisibility, sufficient to recover gcd(L,|C|)/L <= gcd(a,|A|)gcd(b,|A|)/(ab) when k,a,b>0. For a>b apply same declaration with a,b swapped, abs difference preserved. No extra row or strengthening needed beyond the natural divisibility form; no rational division infrastructure. Still need actual g/quotient bindings, positive denominator inequality, aggregate harmonic divisor sum and second moment. Do not call this the aggregate proof or count F043 closed.

Source 78e8fce0177e46b3c19e65ccc87d442e2efaea8a blob c00ce6a44179b6c0cba7f0d294e71e893b04556c, ReciprocalPairZeroGcd.lean. Task 11d14fd96cc84b12bd1254711b27aade state {"task_id":"11d14fd96cc84b12bd1254711b27aade","state":"succeeded","cwd":"/workspace","timeout_seconds":50,"cpus":1,"memory_mib":1500,"created":1796880520.5469391,"started":1796880584.4758239,"ended":1796880585.2026336,"exit_code":0,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-zero-gcd-20261210.W3p2Zy
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_pair_zero_gcd_dvd' depends on axioms: [propext, Quot.sound]
	Command being timed: "timeout 20s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPairZeroGcd.olean -i ReciprocalPairZeroGcd.ilean ReciprocalPairZeroGcd.lean"
	User time (seconds): 0.19
	System time (seconds): 0.08
	Percent of CPU this job got: 94%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:00.28
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 481904
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 2
	Minor (reclaiming a frame) page faults: 12252
	Voluntary context switches: 53
	Involuntary context switches: 5
	Swaps: 0
	File system inputs: 160
	File system outputs: 48
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
7740c53de2a3661a3e4727d5e8d89b1ae45145454031a7033d377ea1e28fe2c0  ReciprocalPairZeroGcd.lean
0012ebc57a685ee0e25ce750b57f183518103ddb22ff906e5af90c05bf013a0e  ReciprocalPairZeroGcd.olean
1dc2ee5252960e3f741e40e075935b34768731bc4f897ae2f016588d1848e4f9  ReciprocalPairZeroGcd.ilean
STRICT_PASS
ImbalancedChen.Part3.reciprocal_pair_zero_gcd_dvd (k a b A : Nat) (hab : a ≤ b) (hc : a.gcd b = 1) :
  (k * (a * b)).gcd (A * (b - a)) ∣ k * (a.gcd A * b.gcd A)
'ImbalancedChen.Part3.reciprocal_pair_zero_gcd_dvd' depends on axioms: [propext, Quot.sound]
KERNEL_IMPORT_PASS

```
Exact Git blob check, strict Init-only compile then independent leanchecker and import axiom check in a single bounded task (1cpu1500MiB, timeout50s). No repeated heavy import, no rebuild, no A/C/G19 edits. No synthetic test claim or certified finite coverage. Main skill reread. New independently accepted local declarations 0 until task receipt, new S1/frozen formula closures 0. Next obtain this check, then bind actual zero gcd aggregate; phase import remains separately blocked. F041/F043 OPEN.