# F043 — accepted integer reciprocal pair core (local ancestor only)

Baseline 59c2e49f8c737c1a374de2c8e43b435d9cb42344; source eeacd76fb684bafc4894d67a5934920b889bb1fd, blob 8c51c41da2b0da91fd0b9186cf71b5eb6135e085. S1 b=3/4, frozen S2/F041/F043 unchanged. Actual declaration ImbalancedChen.Part3.reciprocal_pair_common_denominator_int. Its conditional integer relations qt=1+Lj and Bx=B'y=L are arithmetic facts to be derived from the original common denominator and coprimality in the consumer, not new external inputs. Only Init imported. Lean 4.33.0-rc1 commit 62eed1db4d67327ec8120be05f1a1b0847d74561. Exact Git blob and all three SHA-256 hashes verified on independent check; strict warnings-as-errors exit0 0.48s, leanchecker exit0 0.27s, actual import and #print axioms repeated, only propext and Quot.sound. Source and object directory /workspace/b-f043-reciprocity-integer-core-r2-20261210.yZyrXJ. No independent actual ZMod/analytic consumer acceptance yet.

Task b00ed03ffab04065aaac962df818d4ce: {"task_id":"b00ed03ffab04065aaac962df818d4ce","state":"succeeded","cwd":"/workspace","timeout_seconds":30,"cpus":1,"memory_mib":1500,"created":1796878470.3051379,"started":1796878832.2289734,"ended":1796878832.764961,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-reciprocity-integer-core-r2-20261210.yZyrXJ
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_int' depends on axioms: [propext, Quot.sound]
	Command being timed: "timeout 20s lean -DElab.async=false -DwarningAsError=true -o ReciprocalCommonDenominator.olean -i ReciprocalCommonDenominator.ilean ReciprocalCommonDenominator.lean"
	User time (seconds): 0.26
	System time (seconds): 0.21
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:00.48
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 488188
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 11
	Minor (reclaiming a frame) page faults: 12854
	Voluntary context switches: 82
	Involuntary context switches: 3
	Swaps: 0
	File system inputs: 2056
	File system outputs: 144
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
655a52f8d75d877e09d3ab1239dc7b3061386655b870b57ebe2bf694313cc195  ReciprocalCommonDenominator.lean
b145b8b865cde891d43842f01279a97f162c22e4b5b8f5d4148c4b356574b03a  ReciprocalCommonDenominator.olean
69a68ea27a48739af733ea76c04eef0bf4171db66727e26ac57d67e6f6a6e6da  ReciprocalCommonDenominator.ilean
STRICT_PASS

```

Task 26c8bc3f36ca47ae97a4f47242ed7b36: {"task_id":"26c8bc3f36ca47ae97a4f47242ed7b36","state":"succeeded","cwd":"/workspace","timeout_seconds":35,"cpus":1,"memory_mib":1500,"created":1796878894.9894779,"started":1796878920.768302,"ended":1796878921.5727503,"exit_code":0,"cancel":0,"truncated":0}
```
ReciprocalCommonDenominator.lean: OK
ReciprocalCommonDenominator.olean: OK
ReciprocalCommonDenominator.ilean: OK
PHASE_KERNEL
/opt/lean/bin/leanchecker
	Command being timed: "timeout 20s leanchecker ReciprocalCommonDenominator"
	User time (seconds): 0.14
	System time (seconds): 0.12
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:00.27
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 445748
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1
	Minor (reclaiming a frame) page faults: 13340
	Voluntary context switches: 15
	Involuntary context switches: 5
	Swaps: 0
	File system inputs: 6400
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_pair_common_denominator_int (q L t j B B' x y A : Int) (ht : q * t = 1 + L * j)
  (hx : B * x = L) (hy : B' * y = L) :
  B * -(x * j) = 1 - q * t ∧
    B' * -(y * j) = 1 - q * t ∧
      A * (-(x * j) - -(y * j)) = -(A * (x - y) * j) ∧ L * -(A * (x - y) * j) = A * (x - y) - q * (A * (x - y) * t)
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_int' depends on axioms: [propext, Quot.sound]
KERNEL_IMPORT_PASS

```

Archive packaging task dff5f44959a54dea91f6b36bb8c4d54b state at this checkpoint {"task_id":"dff5f44959a54dea91f6b36bb8c4d54b","state":"queued","cwd":"/workspace","timeout_seconds":15,"cpus":1,"memory_mib":512,"created":1796878944.9530907,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0}. Do not claim upload or restore until successful task output, base64 exact readback and archive digest. No duplicate job. Existing mathlib-heavy import bottleneck unchanged, no heavy task or new speculative source submitted. Next indispensable consumer is ZMod cast of the accepted integer equations, using original unitOfCoprime construction and exact stdAddChar phase; only then actual sharp reciprocal prefix and second moment. Existing sharpReciprocalPrefix candidate remains uncompiled. No added coverage claims. No A/C/G19 edits; main skill read. Terminal delta: S1 hUpper | F043 common denominator reciprocal pair | original modulus second moment | before strict and independent check pending | Init integer arithmetic and original exact common denominator derivation | after one accepted local integer declaration, source and object hashes matched, kernel/import pass | certified finite coverage 0 | remaining ZMod and phase bridge, sharp interval completion, gcd aggregate, variation, actual smoothing and original consumers | new S1 and frozen closures 0, F041/F043 OPEN.