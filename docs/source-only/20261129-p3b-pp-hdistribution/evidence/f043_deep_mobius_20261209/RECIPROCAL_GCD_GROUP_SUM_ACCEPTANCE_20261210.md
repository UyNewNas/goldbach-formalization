# F043 — accepted finite gcd-group sum
S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Prior actual-pair acceptance and archive recorded in 57129339304663a6e31a25f5413bb7ea435f358b. New necessary local declaration ImbalancedChen.Part3.reciprocal_pair_gcd_group_sum_le. Exact source commit db9ffd6073e34d1ba07b99d79866f4006df1537a blob e89621b0406dc93ac4b86245447de7d40aad73b3. Initial minimal import successful 2.77s, source failed solely rewrite mismatch; replace rw [sum_product] by direct (sum_product R (R.product R) W).trans, same statement. Actual strict+kernel task 0a28551ef3b949eda771309206f82287: {"task_id":"0a28551ef3b949eda771309206f82287","state":"succeeded","cwd":"/workspace","timeout_seconds":105,"cpus":2,"memory_mib":5000,"created":1796881532.0382977,"started":1796881540.4503133,"ended":1796881561.1972935,"exit_code":0,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-gcd-group-sum-r2-20261210.eXFgQX
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_pair_gcd_group_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
	Command being timed: "timeout 35s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPairGcdGroupSum.olean -i ReciprocalPairGcdGroupSum.ilean ReciprocalPairGcdGroupSum.lean"
	User time (seconds): 1.45
	System time (seconds): 0.71
	Percent of CPU this job got: 96%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.24
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1734404
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 41
	Minor (reclaiming a frame) page faults: 43184
	Voluntary context switches: 279
	Involuntary context switches: 13
	Swaps: 0
	File system inputs: 13384
	File system outputs: 200
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
77af8e3cc5d5a6e94ee1a9fc5c2f6fb4bfc8ee85c0a5d64685a7a01480bb745f  ReciprocalPairGcdGroupSum.lean
7334989c8c50d217d8e0da19750b77022bf69676f516247a6a69db53c693007c  ReciprocalPairGcdGroupSum.olean
b5f4b1b8741791b21b17607873ebc84a40f6bad8b7159085f0dd05852999a182  ReciprocalPairGcdGroupSum.ilean
STRICT_PASS
PHASE_KERNEL
	Command being timed: "timeout 40s leanchecker ReciprocalPairGcdGroupSum"
	User time (seconds): 3.44
	System time (seconds): 12.68
	Percent of CPU this job got: 93%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:17.30
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1484336
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 36270
	Voluntary context switches: 5888
	Involuntary context switches: 75
	Swaps: 0
	File system inputs: 49232
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_pair_gcd_group_sum_le (A U : ℕ) :
  ∑ n ∈ Finset.Icc 1 U,
      ∑ n' ∈ Finset.Icc 1 U, ↑((n / n.gcd n').gcd A) / ↑(n / n.gcd n') * (↑((n' / n.gcd n').gcd A) / ↑(n' / n.gcd n')) ≤
    ↑U * (∑ a ∈ Finset.Icc 1 U, ↑(a.gcd A) / ↑a) ^ 2
'ImbalancedChen.Part3.reciprocal_pair_gcd_group_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
KERNEL_IMPORT_PASS

```
Strict build exit0 2.24s, independent kernel exit0 17.30s, actual import passed and axioms only propext/Classical.choice/Quot.sound. Initial failed elaboration included generated sorryAx and was never accepted; revised proof audit has none. No new axioms, no scope changes. Source and object SHA256 in receipt. Archive task 53cf3fd0f1aa45faa6c4f717fae29d77 exit0; actual ZIP 32445 bytes SHA256 4d6e2ff1248018d9b096377334a9f725950c75d70436d727a3ec0456adac9bd1; repository Base64 archive at 43238d2655cfa783149ca78909a9362092653552 blob 370638d0867640d74f1346b5ca8c1a6bbde36379 exact 43261-char readback. Not Release; no independent clean restore of these two new archives. Requires pinned Mathlib and Init actual-pair and zero-gcd objects; retain /workspace/b-f043-gcd-group-sum-r2-20261210.eXFgQX and dependency paths. All newly accepted objects persisted in repository.
Actual inequality: sum_{1<=n,n'<=U} f(n/g)f(n'/g) <= U*(sum_{1<=a<=U} f(a))^2, g=gcd(n,n'), f(a)=gcd(a,A)/a. Enlarge only nonnegative majorant, including diagonal; original non-diagonal phase not altered. Injective triple map and fixed cube verified. Existing gcd pointwise divisibility instantiated at actual long pair in previous task, still need positive-real denominator and both-order bound, harmonic scalar bound. The harmonic adapter import previously timed out; narrow Mathlib finite-sum imports demonstrably work now; next use narrow harmonic provider and simple divisor-multiple reindex only if original heavy provider remains inaccessible; no duplicate full proof or uncontrolled retries. Phase import remains blocked; sharp prefix candidate and Abel variation still open. New independent local acceptances this turn +2 (actual reduced pair and group sum); new archives +2; new certified finite coverage 0; new S1/frozen formula closures 0; F041/F043 OPEN. Main and reuse skills read. No A/C/G19 edits.