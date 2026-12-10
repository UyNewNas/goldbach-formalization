# G3 S1 standalone Lean runtime control — 2026-12-10

Base 1d4339cb2d3963fbd4aa58e763792adecbcf5dd4. Infrastructure blocked for G3, no new proof acceptance. Task 15588f2cf9594ac7b91fed382b0748b7, state failed, exit 42. No shared cache mutations or changes to C/G19. Lean 4.33.0-rc1 commit 62eed1db4d67327ec8120be05f1a1b0847d74561.

With LEAN_PATH unset and single thread, prelude-only file succeeds in 2.01s; import Init and #check Nat succeed in 10.06s. This demonstrates minimal runtime works with longer bound, not full environment recovery. strace not found in PATH. Actual AtomPrimeLimit import and existing #check still exceeds 45s, 43.50s system CPU vs 1.48s user CPU. This is not a new theorem elaboration failure. No first declaration execution. Existing First.lean and AtomPrimeLimit.olean hashes checked before import. All prior accepted replays preserved. No new numerical coverage, F/S1 or G3 closure. Root cause not established.

## Raw receipt
```json
{"task_id":"15588f2cf9594ac7b91fed382b0748b7","state":"failed","cwd":"/workspace/goldbach-line-a","timeout_seconds":170,"cpus":2,"memory_mib":4096,"created":1796868399.3780074,"started":1796868399.4548385,"ended":1796868459.3444507,"exit_code":42,"cancel":0,"truncated":0}
```
```text
CONTROL_ROOT=/workspace/g3-s1-runtime-control-20261210.p54GgC
/opt/lean
START Prelude.lean
WALL=2.01 USER=0.09 SYS=1.92 RSS=92708 MAJFAULT=4
END Prelude.lean rc=0
START InitProbe.lean
Nat : Type
WALL=10.06 USER=1.14 SYS=8.43 RSS=463588 MAJFAULT=13
END InitProbe.lean rc=0
INIT_RECOVERED
START AtomProbe.lean
Command exited with non-zero status 124
WALL=45.50 USER=1.48 SYS=43.50 RSS=594700 MAJFAULT=119
END AtomProbe.lean rc=124

```

## Stop gate
Do not repeat the same diagnostic or full proof on this runtime. For an alternate compatible worker, first verify exact Lean version, manifest and access to complete existing source/object chain; do not copy/rebuild other lines or assume compatible objects. A longer import-only run would establish whether this is merely slowness, but must be justified by resource budget and not repeated blindly. Current actual first declaration remains actual_prime_test_eq_sum_atoms (First.lean SHA256 45ada5f7f78e0e2efa6c19032fdd7264f9f41516aba1e4fb419a8b73d124247f). Complete transitive provenance and independent kernel review still open.
