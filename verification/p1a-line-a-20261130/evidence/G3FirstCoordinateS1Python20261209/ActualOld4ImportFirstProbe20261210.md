# G3 S1 old4 mean — import vs first declaration diagnostic, 2026-12-10

Base 0e5c704d79379a4ad40b9f127f35a78ccaed5120. Status OPEN / NOT_ACCEPTED unless terminal proof receipt is present. No new F/S1 formula, numerical coverage, or mathematical hypotheses. Previous combined run timed out at 100s, and split run 93a90e06cb3f4031a74177d7c68f2ca8 timed out at 150.192s, exit 137, no first axiom report. Neither demonstrates a mathematical proof error.

```text
REPLAY=/workspace/g3-s1-old4-mean-20261210.HxwTvM/Old4Mean.lean
5758bc55d365709832dcaba27e3b8079f27f1722a438cdd11af4400422cc2055  /workspace/g3-s1-old4-mean-20261210.HxwTvM/Old4Mean.lean
6469 /workspace/g3-s1-old4-mean-20261210.HxwTvM/Old4Mean.lean

```

Two-round stop gate: no more repeated full replay. Single bounded diagnostic afd2a753533945b291fc7b98fd8917c7, state failed, exit 21 at observation. Verify existing old4 source SHA256 5758bc55d365709832dcaba27e3b8079f27f1722a438cdd11af4400422cc2055 and AtomPrimeLimit.olean SHA256 88537cb7c02c00bed6f65f577585b95ba1d71c87df5c63a77435efdb5691312f. First probe imports AtomPrimeLimit and #checks actual_source_test_eq_sum_atoms, wall timeout 45s. Only after successful import, run a single original actual_prime_test_eq_sum_atoms declaration (exact proof body with local maxHeartbeats 200000 and profiler true, no mathematical changes), with its original #print axioms and wall timeout 75s, emit First.olean only on success. Both timed using /usr/bin/time wall and RSS. Scratch /workspace/g3-s1-old4-first-probe-20261210.g0PnFx, First.lean SHA256 45ada5f7f78e0e2efa6c19032fdd7264f9f41516aba1e4fb419a8b73d124247f. 2 CPU, 4096 MiB, outer timeout 140s, same verified read-only dependencies. Do not infer elaboration slowness until import probe returns.

## Actual diagnostic output at observation
```text
PROBE_ROOT=/workspace/g3-s1-old4-first-probe-20261210.g0PnFx
45ada5f7f78e0e2efa6c19032fdd7264f9f41516aba1e4fb419a8b73d124247f  /workspace/g3-s1-old4-first-probe-20261210.g0PnFx/First.lean
IMPORT_START
Command exited with non-zero status 124
IMPORT_WALL=45.11 RSS_KIB=565772
IMPORT_EXIT=124

```

## Decision gate
If import times out: investigate actual compiler resource pressure / object loading with minimal import and measured resources, no more proof refactoring. If import succeeds but first theorem fails: inspect heartbeat/profiler diagnostics, retain exact original statement and optimize only necessary proof-body reduction (avoid deep unfolding of actual profile). If first theorem succeeds: reuse its object, then next original refined integral limit and equality. No parallel tasks on same single-worker compiler, no modification to G19/C or original mathematical sources, no new assumptions. Existing accepted continuous integration chain and actual lifted-atom test preserved. Complete transitive provenance and independent kernel review remain open.
