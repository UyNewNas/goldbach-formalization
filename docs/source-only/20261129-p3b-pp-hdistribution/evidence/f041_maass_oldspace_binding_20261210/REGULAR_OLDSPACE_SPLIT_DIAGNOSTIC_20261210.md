# F041 S03 split diagnostics and repair
S1 b=3/4; frozen 1106/S2/F041/F043 unchanged. Exact revised source 927a11030ce9bc9e0b10b69a79afdf50f2d251d3, blob 8ed08e28b1fd176809173b46635d958a9ecc48d8, SHA256 edcd864087ecd3450774802962f0e6b2fc06451a33e5b624c6f888057a3d6dd7. Consumer maassPacket_of_classical hABL.

- Import-only task 7f561be1878249279b9e8607f917dddc exit0; 25.69s wall, RSS7153928 KiB, user8.97s system14.75s, major faults523, no swap. Same two imports, same inherited overlays. No rebuild required on this evidence.
- Isolated finite-block diagnostic c70c8b37d7b24de19fec46a2c0502f31 exit0, 9.74s, RSS7205016 KiB. Work /workspace/b-f041-s03-local-check-20261210.k5DbaB/FiniteBlock.lean; exact candidate hlocal proof with target finite block only, strict warningAsError, 180000 heartbeat; no extra mathematical assumptions. Diagnostic, not a new production declaration or independent kernel acceptance.
- Sum interface check 44107f4b43a24dbfb02cd619e28cf395 exit0, 5.68s, RSS7189772 KiB. Nine names resolved: ENNReal.tsum_sigma, Equiv.tsum_eq, ENNReal.tsum_mul_left, ENNReal.tsum_le_tsum, ENNReal.ofReal_sum_of_nonneg, ENNReal.ofReal_mul, ENNReal.ofReal_pow, ofReal_norm, tsum_fintype.
- Isolated outer aggregate diagnostic 3dfd4cbe2a414b0f8abeb40c5bb91e8d exit1, 18.86s, RSS7192708 KiB. Work /workspace/b-f041-s03-aggregate-check-20261210.WPCU15/Aggregate.lean. Scratch assumes hLocalInput solely to isolate hfinite/hsum; this premise is NOT added to production. First actual error at rw [ENNReal.tsum_sigma] cannot match dependent function; second unknown mul_le_mul_left'. hfinite conversion had no reported error. Scratch sorryAx is failed elaboration, not accepted proof.
- Revised production source introduces Q for literal original spectral term, explicitly applies ENNReal.tsum_sigma (fun a i => Q (idx ⟨a,i⟩)), uses gcongr for monotonicity and the already accepted ofReal_norm rewrite. Finite-block proof and theorem statement unchanged, no hLocalInput premise.

Revised strict task a9327cc769614021b3ace7a7c0c039f8: same accepted dependencies, exact source identity check, timeout65s lean -DElab.async=false -DwarningAsError=true -o ActualRegularOldspaceApplicationCandidate.olean -i ActualRegularOldspaceApplicationCandidate.ilean ActualRegularOldspaceApplicationCandidate.lean. State at receipt {"task_id":"a9327cc769614021b3ace7a7c0c039f8","state":"succeeded","cwd":"/workspace","timeout_seconds":80,"cpus":4,"memory_mib":10000,"created":1796873301.0267324,"started":1796873301.0470552,"ended":1796873326.0076158,"exit_code":0,"cancel":0,"truncated":0}.
Output at receipt:
```
WORK=/workspace/b-f041-regular-oldspace-r3-20261210.1NIrK3
edcd864087ecd3450774802962f0e6b2fc06451a33e5b624c6f888057a3d6dd7  ActualRegularOldspaceApplicationCandidate.lean
STRICT_S03
'ImbalancedChen.Part3.M001.actual_regular_packet_of_oldspace_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
elapsed=24.86 rss_kib=7241956 exit=0
STRICT_PASS
362f287e299709e2ecd85cd7a816584ec8e48383e42966b7b9d22033d31f8c09  ActualRegularOldspaceApplicationCandidate.olean
62ebde21c2e42dec09fa69c52ae93619d1c977779616fd4473c5b1831842db5c  ActualRegularOldspaceApplicationCandidate.ilean

```
No new independently kernel-accepted production declaration at receipt. Do not retry without actual diagnostics. Next exact action: inspect final strict status, resolve first remaining source issue if any, otherwise verify hashes and independent kernel. Original actual oldspace decomposition/applicability remains uninstantiated; S03/S04 conditional reductions do not close F041. S04/probe/block accepted objects preserved. No new external input, A/C/G19 changes or expanded proof scope. New certified finite coverage 0, S1/frozen formula closures 0.