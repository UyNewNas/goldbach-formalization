# F043 — archive accepted integer core and isolate ZMod timeout

S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Baseline 5c9eaab017a6f193ef2b6449b39d4702390de063. Integer core accepted in f29029015fbaa2bfdb8a58151eec2bed62d436fe, no new acceptance this checkpoint.

Archive task dff5f44959a54dea91f6b36bb8c4d54b exit0. ZIP 25558 bytes, SHA256 b124c83004e8e1514c0df39fe083641820a2cebc0a03b6d8d55fecaaa9e2f3e1. Actual repository archive ReciprocalCommonDenominator.zip.b64 at commit 10d77baf19089de1b7fd4b43f0f5836252d7e10b, blob b39e004054e6ea31086ffd14c8dd37d6f5138cf2; exact 34081-char content readback matched. Includes source, .olean, .ilean, ImportCheck.lean and SHA256SUMS. GitHub Release asset not uploaded; repository Base64 fallback. Restore via base64 -d, unzip, sha256sum -c SHA256SUMS, LEAN_PATH="$PWD" leanchecker ReciprocalCommonDenominator and lean -DElab.async=false -DwarningAsError=true ImportCheck.lean with original Lean4.33.0-rc1 pin. Clean restore queued below, not yet accepted. Existing local objects retained.

ZMod attempt c1928ea8090f4298a682d04b43f38521: {"task_id":"c1928ea8090f4298a682d04b43f38521","state":"failed","cwd":"/workspace","timeout_seconds":65,"cpus":2,"memory_mib":5000,"created":1796879241.6711605,"started":1796879601.8338194,"ended":1796879652.1758943,"exit_code":124,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-reciprocity-zmod-20261210.g3oKWH
/workspace/b-f043-reciprocity-integer-core-r2-20261210.yZyrXJ/ReciprocalCommonDenominator.olean: OK
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Data/ZMod/Basic.olean
/workspace/b-f043-reciprocity-integer-core-r2-20261210.yZyrXJ/ReciprocalCommonDenominator.olean
PHASE_STRICT
Command exited with non-zero status 124
	Command being timed: "timeout 50s lean -DElab.async=false -DwarningAsError=true -o ReciprocalZModBinding.olean -i ReciprocalZModBinding.ilean ReciprocalZModBinding.lean"
	User time (seconds): 32.80
	System time (seconds): 16.27
	Percent of CPU this job got: 97%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:50.18
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1568548
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 2697
	Minor (reclaiming a frame) page faults: 41223
	Voluntary context switches: 2839
	Involuntary context switches: 175
	Swaps: 0
	File system inputs: 999176
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 124

```
Both direct imports resolved, exact accepted integer olean verified. No diagnostic before timeout. User CPU 32.80s vs sys16.27s, so cannot assert pure I/O. Remove both automated search branches in existing candidate using exact pinned ZMod.coe_mul_inv_eq_one and IsUnit.mul_right_inj; source 3277fcf52b9c7a551ad04c274c546e23371ea455 blob bc6b3d2eab7c23f5fb3b15da24db6c7e25ce473e, exact Git readback. Same statement and hypotheses. This is a static targeted repair, not a claim of correctness or actual Lean error diagnosis. No new wrapper or added input. One changed-condition diagnostic task fd5e0052c59245c58aa774e044b2bf8a first verifies ZIP and extracts a fresh isolated core, checks all SHA256, leanchecker/import, then measures import-only Mathlib.Data.ZMod.Basic and core with #check ZMod.coe_mul_inv_eq_one (55s), only if that succeeds compiles exact revised source (45s); timeout125s, 2cpu 5000MiB. State {"task_id":"fd5e0052c59245c58aa774e044b2bf8a","state":"queued","cwd":"/workspace","timeout_seconds":125,"cpus":2,"memory_mib":5000,"created":1796879807.1197069,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0}. If import fails, stop and distinguish from candidate elaboration. If source fails, repair actual diagnostic only. If timeout again, do not submit repeated same root jobs. No heavy rebuild/cache modification or other task cancellation. No new verified declarations/coverage/S1/frozen closures. F041/F043 OPEN. Next recover diagnostic and independently validate ZMod before real phase bridge. Main skill reread. No A/C/G19 changes.