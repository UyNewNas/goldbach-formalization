# G3 S1 minimal original sum consumer — 2026-12-10

Base 40dc948be6844e6ff5f5ee24fce309ecea0db282. Status OPEN / INFRASTRUCTURE_RECOVERY_NOT_CONFIRMED. Alternate workspace returned 429, local artifact sandbox has no Lean executable. No migration asserted. Revisit previous stop gate only because source-side cache conditions changed (current read-only resource snapshot and sub-10ms direct reads of two representative objects) and import dependency is strictly reduced, not another identical run. Direct file read speed is not evidence of recovered Lean imports.

Read-only task f4d6ebfc032d4c029bed01f552ff327e, state succeeded, exit 0, actual output below.
```text
RUNTIME_SNAPSHOT
Thu Dec 10 03:09:17 UTC 2026
 11:09:17 up  2:57,  0 users,  load average: 0.71, 0.40, 0.48
               total        used        free      shared  buff/cache   available
Mem:           20000        1616        2011           2       16650       18383
Swap:           8192          16        8175
Filesystem      Size  Used Avail Use% Mounted on
/dev/sdd       1007G  139G  818G  15% /workspace
/dev/sdd       1007G  139G  818G  15% /opt/lean
/proc/pressure/cpu
some avg10=0.09 avg60=0.02 avg300=0.04 total=368706674
full avg10=0.00 avg60=0.00 avg300=0.00 total=0
/proc/pressure/io
some avg10=0.12 avg60=0.02 avg300=0.30 total=339629350
full avg10=0.12 avg60=0.02 avg300=0.30 total=337514248
/proc/pressure/memory
some avg10=0.00 avg60=0.00 avg300=0.00 total=168665967
full avg10=0.00 avg60=0.00 avg300=0.00 total=168439612
MOUNT_TYPES
ext2/ext3 /workspace
ext2/ext3 /opt/lean
ext2/ext3 /workspace/goldbach-line-a/.lake/packages/mathlib
EXACT_FIRST_SOURCE
import AtomPrimeLimit
namespace ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthEligibilityPartition
set_option maxHeartbeats 200000 in
set_option profiler true in
theorem actual_prime_test_eq_sum_atoms
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a b : ℝ)
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) (N : ℕ) :
    actualPrimeBoxTestSum N (fun _ : Fin 5 => a) (fun _ => b)
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j).indicator
          (actualOldTest e chi omega m j rows licensed)) =
      ∑ s : Pattern rows, actualPrimeBoxTestSum N (fun _ : Fin 5 => a) (fun _ => b)
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j ∩ liftedAtom rows s).indicator
          (fixedOldTest (e : ℝ) (selectedSeed e m j) rows licensed s)) := by
  unfold actualPrimeBoxTestSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [actual_source_test_eq_sum_atoms e chi m omega J5 j hj rows licensed,
    Finset.mul_sum]
#print axioms actual_prime_test_eq_sum_atoms

end
end ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
LOCAL_ATOM_SOURCE_IMPORT
import ActualDomination
OBJECT_READ_CONTROL
ZeroCutoff.olean 5776400 b50d2ff6a199bf197062e3979829c69fb5ae8d0f32e5342215ccf09aa6852f47 read_wall 0.0081 sys 0.0039 user 0.0012
Set.olean 452288 5cd7b60b8c6541cd81ec2ded22ee9d90fd77d671aa4c59101e6d043cbe54802a read_wall 0.0015 sys 0.0 user 0.0006
READ_CONTROL_PASS

```

Single target actual_prime_test_eq_sum_atoms. Original First.lean SHA256 45ada5f7f78e0e2efa6c19032fdd7264f9f41516aba1e4fb419a8b73d124247f. Replace only first import AtomPrimeLimit with LocalAtom, assert entire remainder of bytes equal. Reduced source SHA256 6434e63f09a19b50b08b400170725830d8695c8c8fa3eb5af0012bca461c22f2. This is an attempted minimal provider, not proven sufficient until actual acceptance. Use consolidated verified handoff lib (LocalAtom.olean SHA256 993d839aaab7b8c6cfa85b019b405e738290b27f2d255762462f116c72ed0631) followed by original C/G19 and package search roots, read-only. Task af83d509297a4457824e5d7424fa0cc7, state running, exit null, 2 CPU, 4096 MiB, Lean -j1 with 75s inner deadline and 90s outer limit. No full replay, no changed statement/proof body, no new mathematics, no interference with C/G19.

```text
MIN_ROOT=/workspace/g3-s1-first-min-import-20261210.p1kiDX
6434e63f09a19b50b08b400170725830d8695c8c8fa3eb5af0012bca461c22f2  /workspace/g3-s1-first-min-import-20261210.p1kiDX/First.lean
MIN_IMPORT_FIRST_START
Command exited with non-zero status 124
WALL=75.18 USER=4.09 SYS=48.67 RSS=4214264 MAJFAULT=46522
FIRST_EXIT=124

```

Stop gate: poll existing task before any further work. If no terminal receipt, do not count acceptance. If timeout again, retain archive and stop submitting repeated variants; operator recovery or demonstrably compatible independent environment required. If PASS, record exact object hash and use First with AtomPrimeLimit for original refined old4 limit, avoiding duplicate declaration imports. G3 root, original module build, full transitive provenance and independent kernel check remain open. No new F/S1 closure.
