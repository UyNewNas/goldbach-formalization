# F043 V4 — tagged replay and medium boundary (2026-12-14)

Status: PARTIAL_COMPILED, no new kernel acceptance in this round. All new compile jobs carry task_tag=F043. No production source changed.

## Replay

- 2c763af044da45aa91ccf5d06996781b: read-only dependency diagnostics succeeded.
- d4be35937866442caa754c28a15bc655: preflight failed (exit 3), original ALL16 cache lacks ImbalancedChen/ActualPrimeFineWordMultiplicity.olean; no Lean proof failure claimed.
- c541ea60c1964e7d830a811264b4b121: scan succeeded; 279 candidate roots checked, one with all four selected files. Candidate root `/workspace/f030-b13-moving-fiber-accept-20261212.lKOPuT/lib` contains AnalyticNumberTheory.olean, ActualPrimeFineWordMultiplicity.olean, LogPrimeBoxMesh.olean and LiuWeight.olean. LogPrimeBoxMesh differs from the earlier F043 object; this is a candidate, not established compatibility.
- 2fafc3c07ce940ea8706d13f2e4e7ddd: queued at latest check, 2 CPUs/6144 MiB, parallel_safe, private /job output. Replays unchanged Roles, WholeMeshOrder, WholeOrderCore with warningAsError; propagates module failure. Do not enqueue a duplicate.
- 7c6306995a334cc59b35057f7d484556: queued read-only downstream inventory, 1 CPU/512 MiB, parallel_safe.

## Exact boundary after replay

Read the existing `candidates/F043V4NativeWholeCellBridge.lean`, `F043V4LiveMediumAtom.lean` and `F043V4LiveMediumTensor.lean` on this branch. The first binds the actual sorted source to the computed tensor plus the **exact retained remainder**; it does not bound that remainder. The second selects a common N0 via max of the geometry, fixed-beta and scale thresholds and gives MediumAdmissible and HeadWindow for a live literal fibre with all three gamma supports occupied. The third reconstructs the complex signed tensor with right-closed owner cuts; `tensorMode_eq_signed_atoms` retains the original HB restoration scalar and discrepancy. Its `signed_atoms_occupied_only` removes an owner only when its full arithmetic coefficient vanishes, not because one mode vanishes. None of these candidate statements is a substitute for global coverage or an analytic PP estimate.

Acceptance order: (1) read queued replay and record actual module exits and object hashes; (2) bind the native WholeCell endpoint and physical occurrence precedence to the singleton order using the original source, keeping residual sign (-1)^r and rawBetaWeight rather than identifying it with full-word Mobius; (3) verify the actual WholeCell bridge, including the exact remainder; (4) replay the actual live atom and tensor with their own imports; (5) only then use the original analytic estimate and bound the retained remainder under V4. The native bridge, live atom and tensor have not been promoted from candidates. No G19 files or shared caches modified.
