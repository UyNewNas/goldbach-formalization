# F041 S03 — stop repeated full elaboration pending import-only evidence

Baseline 5e271a597fbaa4542d585d2a944a1f3ad6a01b24. Exact candidate source unchanged from a055cf9802a985eb0f91f98b9dc87d9348505152 (SHA256 143e60ddde4bf02150966722b8596c531d3209fc40e47ca3fd20c9009a6ccb6e). S1 b=3/4; frozen S2/F041/F043 unchanged.

## Diagnostic outcome
Task 62349c24713f4954868b7bab714afb14, work /workspace/b-f041-regular-diagnostic-20261210.3JuSc7, state failed exit124. Local heartbeat reduced to120000 and eight #check commands before theorem. No #check or Lean diagnostic output. /usr/bin/time -v: wall70.22s, user12.93s, system54.03s, RSS7192292 KiB, major faults5591, minor faults255739, file-system inputs1677936, swaps0. This is evidence of substantial read/kernel overhead, not proof that import is the exclusive cause; no Lean error or OOM diagnosed. Prior strict timeout exit124 and interface check timeout preserved. Do not repeat full build.

## Reuse audit
Exact existing Part3ActualRegularSieveApplication.lean already proves hpow (x : ℂ) : ENNReal.ofReal (‖x‖ ^ 2) = ‖x‖ₑ ^ (2 : ℕ) by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]. Part3ActualMaassPacketApplication.lean uses the same rewrite at the actual consumer. Thus use this precise rewrite in hsum when a real diagnostic calls for it, not a new conversion lemma. Existing Part3ActualRegularSieveApplication also uses ENNReal.tsum_mul_left and tsum_fintype. Do not duplicate finite packet comparison. No source edits based solely on guesses.

## One isolated import-only diagnostic
Task 7f561be1878249279b9e8607f917dddc: same two imports as S03, no theorem and no #check. Direct dependency resolution with lean --deps, stat of two direct objects, read-only memory availability, then /usr/bin/time -v timeout 45s lean -DElab.async=false ImportOnly.lean. Same accepted S04/probe/block/same-family overlays. State at receipt {"task_id":"7f561be1878249279b9e8607f917dddc","state":"running","cwd":"/workspace","timeout_seconds":60,"cpus":4,"memory_mib":10000,"created":1796873052.6647844,"started":1796873087.3411064,"ended":null,"exit_code":null,"cancel":0,"truncated":0}.
Output at receipt:
```
WORK=/workspace/b-f041-s03-import-only-20261210.aqAoAn
DIRECT_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/b-f041-exceptional-oldspace-r2-20261210.MWlgOm/ActualExceptionalOldspaceApplicationCandidate.olean
/workspace/b-f041-same-family-root-20261209-r2/lib/ImbalancedChen/Part3ActualMaassPacketApplication.olean
DIRECT_OBJECTS
/workspace/b-f041-exceptional-oldspace-r2-20261210.MWlgOm/ActualExceptionalOldspaceApplicationCandidate.olean
407696 regular file
/workspace/b-f041-maass-packet-20261209-r1/lib/ImbalancedChen/Part3ActualMaassPacketApplication.olean
303704 regular file
RESOURCES
MemAvailable:   18969932 kB
SwapFree:        8294280 kB
IMPORT_ONLY

```
If import-only fails, stop the compiler path and inspect compatible accepted cache/worker or pursue independently necessary original oldspace applicability (not another generic bound). If import-only succeeds, isolate minimal finite-block invocation and sigma aggregation without re-running the whole candidate blindly. No further compile jobs queued this round.
Terminal delta: S1 hUpper | F041 S03 | maassPacket_of_classical hABL | before and after unaccepted candidate | prior S04/actual probe/block PASS preserved | actual I/O-heavy timeout and targeted diagnostic only | newly accepted declarations 0, certified finite coverage 0, new original/S1 closures 0 | root OPEN. No new external inputs or A/C/G19 changes. Fast-feedback skill reread, supporting references previously unavailable.