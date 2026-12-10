# F043 — actual reduced pair binding and harmonic import diagnosis

Baseline dccfcfcc1129c6afec1c88d8fd947117ee2f9073, S1 hUpper b=3/4, frozen S2/F041/F043 unchanged. The harmonic adapter reuses the existing private divisorMultiple_harmonic but import of P3BSharpTwoLongCompletion and Batteries.OpenPrivate failed before elaboration. Task 199ba7fb7d1b4d27beda97eeb26923ea: {"task_id":"199ba7fb7d1b4d27beda97eeb26923ea","state":"failed","cwd":"/workspace","timeout_seconds":115,"cpus":2,"memory_mib":6000,"created":1796880815.7857566,"started":1796881013.5923514,"ended":1796881074.4736035,"exit_code":124,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-gcd-harmonic-20261210.m6qvCR
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/b-f043-deep-mobius-20261209-r1/lib/ImbalancedChen/P3BSharpTwoLongCompletion.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean
PHASE_IMPORT_ONLY
Command exited with non-zero status 124
	Command being timed: "timeout 60s lean -DElab.async=false -DwarningAsError=true ImportOnly.lean"
	User time (seconds): 7.72
	System time (seconds): 51.91
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 1:00.74
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1241812
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 2120
	Minor (reclaiming a frame) page faults: 46662
	Voluntary context switches: 2559
	Involuntary context switches: 65
	Swaps: 0
	File system inputs: 1534112
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 124

```
No proof diagnostic; do not repeat same dependency import or rebuild the full project. Preserve harmonic source candidate. No claim of its acceptance. Alternative next after worker recovery is a narrow divisor harmonic reindex using original harmonic supplier without loading the entire Fourier completion; do not duplicate if existing cached accepted provider is available.

Independent actual pair binding: given literal positive n<=n', d=cm, g=gcd(n,n'), a=n/g, b=n'/g, L=lcm(d*n,d*n'), the new declaration reciprocal_actual_pair_zero_gcd reconstructs both n and n', proves gcd(a,b)=1, L=(d*g)*(a*b) and instantiates the previously accepted reciprocal_pair_zero_gcd_dvd at those exact parameters. The tuple (g,a,b) uniquely determines original pair; the actual sum reindex still needs formal finite sums. Ordered pairs with n>n' are handled by swapping at consumer; no dropping signed pair terms before absolute majorization. This is an actual input specialization needed for the fixed second moment, not a general gcd theorem or altered row. Reuses pinned Lean4 Init 62eed1db4d67327ec8120be05f1a1b0847d74561 src/Init/Data/Nat/Gcd.lean blob 6b3ac409cc1ed8775644c5c6a00a1a59f96fac2b lines449–453 gcd_div_gcd_div_gcd_of_pos_left; src/Init/Data/Nat/Lcm.lean blob 72a9d77088daa17488ea0de6ad074229f85303e1 lines38–45 gcd_mul_lcm, lines77–81 dvd_lcm_left/right, lines132–138 lcm_mul_left; Nat.div_le_div_right from Init/Data/Nat/Lemmas.lean. No fresh gcd/lcm theory, no new external assumptions. Source 17d8dd3098e93acd1e4be9727a96136de3059c79 blob da1410ae1dda8328b68984e9f05d0cf316b26562. Task 091684f1877b41a484443280db5f7a23 verifies actual previous accepted object SHA256, new Git blob, strict compile, independent leanchecker and import. Status {"task_id":"091684f1877b41a484443280db5f7a23","state":"queued","cwd":"/workspace","timeout_seconds":50,"cpus":1,"memory_mib":1500,"created":1796881141.0049021,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0}.
```
(no output yet)
```
One bounded Init-only path, no heavy retry. No acceptance until successful receipt. Remaining phase and harmonic imports, positive denominator normalization, finite pair aggregation, variation, second moment and original consumer. Original proof scope unchanged; A/C/G19 untouched. New S1/frozen formula closures 0, certified finite coverage 0. Main skill reread. Archive of earlier zero gcd core already preserved d1de891ed9187d704acf4946ff43021380788b9b.