# G3 S1 terminal infrastructure stop and exact replay handoff — 2026-12-10

Base d61b05fcf5451c966cbbb11667b1689dd2185cae. Status INFRASTRUCTURE_BLOCKED; no new Lean proof acceptance. The alternate Workspace Compile 27f68009 still returned HTTP 429. Instrumented one-theorem task 4b41218dc73745c980b868fa0229c71b ended failed, outer exit 1, actual Lean exit 143 after the 240-second internal deadline (last sample 245s). Final sample 743337984 bytes physical reads, RSS 722588 KiB, user 325 ticks versus system 23744 ticks. No FIRST_PASS or accepted axiom report. No evidence of a proof-body error. Stop submitting new Lean tasks on this runtime until its loading problem is resolved or compatible migration is demonstrated.

## Final telemetry (remaining suffix after prior evidence)
```text
SAMPLE elapsed=155s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         02:34 00:02:31 98.1 651456 7176520 futex_do_wait
utime_ticks=301 stime_ticks=14870 minflt=23676 majflt=685
rchar: 1459780
wchar: 51
syscr: 16417
syscw: 2
read_bytes: 298921984
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  651456 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=165s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         02:44 00:02:41 98.2 655128 7204304 futex_do_wait
utime_ticks=301 stime_ticks=15872 minflt=23858 majflt=752
rchar: 1474740
wchar: 51
syscr: 16587
syscw: 2
read_bytes: 325877760
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  655128 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=175s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         02:54 00:02:51 98.3 661132 7244192 futex_do_wait
utime_ticks=301 stime_ticks=16872 minflt=24169 majflt=846
rchar: 1499292
wchar: 51
syscr: 16866
syscw: 2
read_bytes: 362106880
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  661132 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=185s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         03:04 00:03:01 98.4 663684 7277392 futex_do_wait
utime_ticks=301 stime_ticks=17888 minflt=24292 majflt=892
rchar: 1509412
wchar: 51
syscr: 16981
syscw: 2
read_bytes: 393854976
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  663684 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=195s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         03:14 00:03:11 98.4 670188 7313344 futex_do_wait
utime_ticks=301 stime_ticks=18883 minflt=24514 majflt=975
rchar: 1527980
wchar: 51
syscr: 17192
syscw: 2
read_bytes: 430473216
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  670188 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=205s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         03:25 00:03:21 98.3 673196 7349588 futex_do_wait
utime_ticks=301 stime_ticks=19868 minflt=24675 majflt=1030
rchar: 1541532
wchar: 51
syscr: 17346
syscw: 2
read_bytes: 465960960
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  673196 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=215s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         03:35 00:03:31 98.3 683308 7416492 futex_do_wait
utime_ticks=302 stime_ticks=20856 minflt=25191 majflt=1214
rchar: 1585532
wchar: 51
syscr: 17846
syscw: 2
read_bytes: 532602880
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  683404 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=225s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         03:45 00:03:41 98.3 709440 7617612 futex_do_wait
utime_ticks=322 stime_ticks=21820 minflt=26277 majflt=1485
rchar: 1674236
wchar: 51
syscr: 18854
syscw: 2
read_bytes: 647249920
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  709440 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=235s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         03:55 00:03:51 98.3 715400 7668748 futex_do_wait
utime_ticks=322 stime_ticks=22811 minflt=26590 majflt=1593
rchar: 1701340
wchar: 51
syscr: 19162
syscw: 2
read_bytes: 695922688
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  715400 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=245s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         04:05 00:04:00 98.1 722588 7716048 futex_do_wait
utime_ticks=325 stime_ticks=23744 minflt=26925 majflt=1722
rchar: 1730732
wchar: 51
syscr: 19496
syscw: 2
read_bytes: 743337984
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  722588 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SINGLE_DEADLINE
LEAN_EXIT=143

```

## Exact minimal handoff
Task 7a7c70a7272643638f30d014ceadfe97, state succeeded, exit 0 at observation. A bounded non-Lean archive job, no compilation, only read copies of 9 already verified replay objects and their matching source files, pending First.lean, pinned manifest, toolchain version, direct import list, SHA256SUMS. No shared cache modification. Not a complete transitive dependency bundle, no archive or upload claim without HANDOFF_ARCHIVE_PASS. The existing external C/G19/Mathlib dependencies are intentionally not duplicated; verify complete identity on receiving worker before import. First.lean remains unaccepted. No new math or scope.

| Object | SHA256 |
|---|---|
| ZeroCutoff | b50d2ff6a199bf197062e3979829c69fb5ae8d0f32e5342215ccf09aa6852f47 |
| FullIntegralTail | d7b8e1d66b4c23955546627eca0a89be769c514f4b5ad74298bccea274d7d426 |
| CoarseMajorant | 327e1333a0ed28dda99912f2fc1a398a8333d9af08e8889b65a1fb1a9cef72ec |
| ActualDomination | 89c090e7f7553a400b2647986c6f9d9b1b92aae6dbaa08dfc22200bbc2134fd2 |
| LocalAtom | 993d839aaab7b8c6cfa85b019b405e738290b27f2d255762462f116c72ed0631 |
| ActualIntegralBridge | a6ff9f219267da44ff87812aa6488c3effbb15736cc5cf8c672e6490e767dcdd |
| FullKernel | 9d0289cec662805c218020abd45a3eccd78f8e7fced52c35fc632c33b6414536 |
| ActualIntegralLimit | 26ceabcd7b1193215adb14c70d771012e26d2963d3983a17f5b2887c76ed8e41 |
| AtomPrimeLimit | 88537cb7c02c00bed6f65f577585b95ba1d71c87df5c63a77435efdb5691312f |

```text
lib/ActualDomination.olean: OK
lib/ActualIntegralBridge.olean: OK
lib/ActualIntegralLimit.olean: OK
lib/AtomPrimeLimit.olean: OK
lib/CoarseMajorant.olean: OK
lib/FullIntegralTail.olean: OK
lib/FullKernel.olean: OK
lib/LocalAtom.olean: OK
lib/ZeroCutoff.olean: OK
metadata/direct-imports.txt: OK
metadata/lake-manifest.json: OK
metadata/lean-toolchain: OK
metadata/lean-version.txt: OK
metadata/scope.txt: OK
src/ActualDomination.lean: OK
src/ActualIntegralBridge.lean: OK
src/ActualIntegralLimit.lean: OK
src/AtomPrimeLimit.lean: OK
src/CoarseMajorant.lean: OK
src/First.lean: OK
src/FullIntegralTail.lean: OK
src/FullKernel.lean: OK
src/LocalAtom.lean: OK
src/ZeroCutoff.lean: OK
ARCHIVE=/workspace/g3-s1-replay-handoff-20261210.E7XqmV.tar.gz
2621938 /workspace/g3-s1-replay-handoff-20261210.E7XqmV.tar.gz
7e0b19b17f7625f898bbb1ca5c16016ccf8f7648b938aa93b3936487b99730ab  /workspace/g3-s1-replay-handoff-20261210.E7XqmV.tar.gz
DIRECT_IMPORTS_BEGIN
import ActualDomination
import ActualIntegralBridge
import ActualIntegralLimit
import AtomPrimeLimit
import CoarseMajorant
import FullIntegralTail
import FullKernel
import ImbalancedChen.ActualExtendedThirdLowerFactorRegularity
import ImbalancedChen.ActualFrozenOwnCubeDensity
import ImbalancedChen.ActualLowerRosserBoundaryExpansion
import ImbalancedChen.ActualPrimeBoxMass
import ImbalancedChen.ActualPrimeIcoCellTestFunctions
import ImbalancedChen.ActualRosserResidualDensity
import ImbalancedChen.ActualSmallEulerNormalization
import ImbalancedChen.FinitePrimeGeometryCore
import ImbalancedChen.FirstExitCandidateGeometry
import ImbalancedChen.FirstExitFrontierTupleReindex
import ImbalancedChen.FirstExitHistoricalLevels
import ImbalancedChen.HistoricalThirdCoarsePolicy
import ImbalancedChen.MovingWeightTransport
import ImbalancedChen.P1OriginalCoarseContinuationCells
import ImbalancedChen.P2OriginalFourthCapProducerInterface
import ImbalancedChen.RosserContinuousSourceUniformity
import ImbalancedChen.RoughAbsoluteDensity
import ImbalancedChen.RoughPowerParameters
import ImbalancedChen.SelectedPrefixBoxCap
import ImbalancedChen.VariableEnvelopeRegularity
import LocalAtom
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.LiminfLimsup
import MathlibNt.SieveTheory.LiLiuGoldbachB8RosserFactor
import MathlibNt.SieveTheory.LiLiuPrereqWFAnalytic
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDensityBoundingSieveBridge
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147LowerFiniteFactor
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLiteralAllDepthLowerRosserExact
import ZeroCutoff
HANDOFF_ARCHIVE_PASS

```

Resume only after archive terminal receipt, actual external dependency compatibility and import test. No binary transfer available via current GitHub connector. No G19/C changes. Zero F/S1 closure. No further identical diagnostic runs. Original module build and independent kernel review remain pending.
