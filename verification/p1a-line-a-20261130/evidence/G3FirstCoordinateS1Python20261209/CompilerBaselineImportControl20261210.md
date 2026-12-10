# G3 S1 compiler baseline import control — 2026-12-10

Base a2462b9b74c5dc41afbde1987676a2dcfc7e7c66. Status INFRASTRUCTURE_BLOCKED / NO NEW PROOF ACCEPTANCE. Existing accepted isolated replays preserved. No proof source modification, no additional mathematics, no change to G19/C or numerical coverage.

Two controlled probes localize the timeout below custom G3 imports. Task da348a07b1494fecb88d5404edcfe831 checks original source and AtomPrimeLimit.olean hashes, snapshots resources, then imports Mathlib.MeasureTheory.Integral.Bochner.Set alone (no custom import). Failed baseline timeout: 25.04s wall, 0.85s user CPU, 23.83s system CPU, RSS 587824 KiB, 177 major faults. Later G3 probes and theorem were NOT executed. Snapshot memory available 18489 MiB, swap used 17 MiB, workspace 818G available, CPU/IO/memory PSI low at snapshot (not continuous monitoring). No evidence of capacity exhaustion from this snapshot. High system CPU time warrants runtime/OS investigation; cause not established.

Task cafcd5baa23c4cc5a74c5e5b4f7fea10 removes all project/scratch/C/G19 entries from LEAN_PATH (only seven Mathlib package roots), uses Lean -j1. Even import Init alone timed out: 10.77s wall, 0.91s user CPU, 9.64s system CPU, RSS 460760 KiB, 104 major faults. Later Mathlib probes NOT executed. Toolchain version 4.33.0-rc1 commit 62eed1db4d67327ec8120be05f1a1b0847d74561. These short bounded timeouts show baseline import slowness; do not infer irrecoverable broken compiler or a specific syscall bug.

## Raw task receipts
```json
{"task_id":"da348a07b1494fecb88d5404edcfe831","state":"failed","cwd":"/workspace/goldbach-line-a","timeout_seconds":220,"cpus":2,"memory_mib":4096,"created":1796868161.5944672,"started":1796868161.6009269,"ended":1796868186.9671726,"exit_code":31,"cancel":0,"truncated":0}
```
```text
DIAG_ROOT=/workspace/g3-s1-import-diagnostic-20261210.RsyLo2
Thu Dec 10 02:02:41 UTC 2026
 10:02:41 up  1:50,  0 users,  load average: 1.58, 2.28, 1.78
               total        used        free      shared  buff/cache   available
Mem:           20000        1511       10560           2        8207       18489
Swap:           8192          17        8174
Filesystem      Size  Used Avail Use% Mounted on
/dev/sdd       1007G  138G  818G  15% /workspace
Filesystem       Inodes   IUsed    IFree IUse% Mounted on
/dev/sdd       67108864 2300981 64807883    4% /workspace
/proc/pressure/cpu
some avg10=1.00 avg60=4.31 avg300=7.75 total=247481895
full avg10=0.00 avg60=0.00 avg300=0.00 total=0
/proc/pressure/io
some avg10=0.04 avg60=0.17 avg300=0.42 total=203825958
full avg10=0.04 avg60=0.17 avg300=0.40 total=202988589
/proc/pressure/memory
some avg10=0.00 avg60=0.00 avg300=0.14 total=167886589
full avg10=0.00 avg60=0.00 avg300=0.14 total=167670897
    PID STAT COMMAND         %CPU %MEM   RSS
      1 Ss   bwrap            0.0  0.0  1364
      2 S    bash             0.0  0.0  3472
     13 R    ps               0.0  0.0  3804
     14 S    head             0.0  0.0  1948
PATH_BUILD_START
PATH_BUILD_DONE
-rw------- 1 1000 1000 228K Dec 10 09:49 /workspace/g3-s1-actual-atom-prime-limit-20261210.hwI2rr/AtomPrimeLimit.olean
-rw------- 1 1000 1000 126K Dec 10 09:33 /workspace/g3-s1-actual-domination-20261210.9aa7H5/CoarseMajorant.olean
-rw------- 1 1000 1000 116K Dec 10 09:42 /workspace/g3-s1-actual-full-kernel-20261210.rWBIKv/ActualIntegralBridge.olean
-rw------- 1 1000 1000 494K Dec 10 09:41 /workspace/g3-s1-actual-full-kernel-20261210.rWBIKv/LocalAtom.olean
-rw------- 1 1000 1000 303K Dec 10 09:36 /workspace/g3-s1-actual-integrability-bridge-20261210.FU8hyx/ActualDomination.olean
-rw------- 1 1000 1000  57K Dec 10 09:46 /workspace/g3-s1-actual-integral-limit-20261210.KqSLpD/ActualIntegralLimit.olean
-rw------- 1 1000 1000  22K Dec 10 09:46 /workspace/g3-s1-actual-integral-limit-20261210.KqSLpD/FullKernel.olean
-rw------- 1 1000 1000 282K Dec 10 09:28 /workspace/g3-s1-majorant-consumer-20261210.UOoqf0/FullIntegralTail.olean
-rw------- 1 1000 1000 5.6M Dec 10 09:25 /workspace/g3-s1-reusable-prefix-20261210.QkniD0/ZeroCutoff.olean
PROBE_START Mathlib.MeasureTheory.Integral.Bochner.Set
Command exited with non-zero status 124
WALL=25.04 CPU_USER=0.85 CPU_SYS=23.83 RSS_KIB=587824 MAJFAULT=177
PROBE_END Mathlib.MeasureTheory.Integral.Bochner.Set rc=124

```
```json
{"task_id":"cafcd5baa23c4cc5a74c5e5b4f7fea10","state":"failed","cwd":"/workspace/goldbach-line-a","timeout_seconds":90,"cpus":2,"memory_mib":4096,"created":1796868218.3872628,"started":1796868224.5207415,"ended":1796868235.840455,"exit_code":41,"cancel":0,"truncated":0}
```
```text
CONTROL_ROOT=/workspace/g3-s1-mathlib-import-control-20261210.ZFhwCV
Lean (version 4.33.0-rc1, x86_64-unknown-linux-gnu, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
Miscellaneous
  -h, --help             display this message
      --features         display features compiler provides (eg. LLVM support)
  -v, --version          display version information
  -V, --short-version    display short version number
  -g, --githash          display the git commit hash number used to build this binary
      --run <file>       call the 'main' definition in the given file with the remaining arguments
  -o, --o=oname          create olean file
  -i, --i=iname          create ilean file
  -c, --c=fname          name of the C output file
  -b, --bc=fname         name of the LLVM bitcode file
      --stdin            take input from stdin
  -R, --root=dir         set package root directory from which the module name

                         of the input file is calculated

                         (default: current working directory)

  -t, --trust=num        trust level (default: max) 0 means do not trust any macro,

                         and type check all imported modules

  -q, --quiet            do not print verbose messages
  -M, --memory=num       maximum amount of memory that should be used by Lean
                         (in megabytes)
  -T, --timeout=num      maximum number of memory allocations per task
                         this is a deterministic way of interrupting long running tasks
  -j, --threads=num      number of threads used to process lean files
  -s, --tstack=num       thread stack size in Kb
      --server           start lean in server mode
      --worker           start lean in server-worker mode
      --plugin=file[=fn] load and initialize Lean shared library for registering linters etc.
      --load-dynlib=file load shared library to make its symbols available to the interpreter
      --setup=file       JSON file with module setup data (supersedes the file's header)
      --json             report Lean output (e.g., messages) as JSON (one per line)
  -E, --error=kind       report Lean messages of kind as errors
      --deps             just print dependencies of a Lean input
      --src-deps         just print dependency sources of a Lean input
      --print-prefix     print the installation prefix for Lean and exit
      --print-libdir     print the installation directory for Lean's built-in libraries and exit
      --profile          display elaboration/type checking time for each definition/theorem
      --stats            display environment statistics
      --incr-save=file   EXPERIMENTAL: save a full incremental snapshot of post-elaboration state at end of run
      --incr-load=file   EXPERIMENTAL: reuse a snapshot saved by `--incr-(header-)save` at start of run
PATH_ENTRIES=7
PROBE_START Init
Command exited with non-zero status 124
WALL=10.77 CPU_USER=0.91 CPU_SYS=9.64 RSS_KIB=460760 MAJFAULT=104
PROBE_END Init rc=124

```

## Stop / resume gate
Stop further theorem submissions on this worker until baseline import recovers. No repeated long proof replays. Next diagnostic only if needed: unset LEAN_PATH, compare prelude vs Init, measure syscalls with strace if already available and authorized; don't alter shared toolchain, reinstall Mathlib, kill other line jobs, or mutate shared caches. Alternative worker only after actual toolchain and complete exact transitive object compatibility checks, no bulk rebuild by default. When baseline import returns normally, test AtomPrimeLimit and then the existing First.lean SHA256 45ada5f7f78e0e2efa6c19032fdd7264f9f41516aba1e4fb419a8b73d124247f (actual_prime_test_eq_sum_atoms). Original combined old4/new5/gated mean and all real arithmetic remainder obligations stay OPEN. No new S1 or original F formula closed. Full transitive provenance and independent kernel review remain open.
