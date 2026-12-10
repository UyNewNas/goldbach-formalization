# G3 S1 first old4 sum — single memory-budget control, 2026-12-10

Base b0c4e48ac985a1abed1bd6192a29df371a00a3d5. Status OPEN / INFRASTRUCTURE_RECOVERY_NOT_CONFIRMED. Previous minimum-import task terminated, exit 1, actual timeout 124; RSS 4214264 KiB near requested 4096 MiB, 46522 major faults. These observations motivate one controlled higher-memory attempt, not a diagnosis of confirmed memory limit exhaustion. No repeated identical test or full proof rebuild. Current available-memory gate requires at least 13 GiB before launching, uses 10000 MiB requested memory, 2 CPU and Lean -j1, 100s inner timeout, 120s outer timeout. Exact same reduced source and LocalAtom object hashes verified. No proof changes; only resource budget and deadline differ. No C/G19 mutations or bulk work. Skill main instructions available; referenced bulk-task optimization file could not be read at its listed relative URI; prior reuse-first assessment retained.

Prior terminal receipt:
```text
MIN_ROOT=/workspace/g3-s1-first-min-import-20261210.p1kiDX
6434e63f09a19b50b08b400170725830d8695c8c8fa3eb5af0012bca461c22f2  /workspace/g3-s1-first-min-import-20261210.p1kiDX/First.lean
MIN_IMPORT_FIRST_START
Command exited with non-zero status 124
WALL=75.18 USER=4.09 SYS=48.67 RSS=4214264 MAJFAULT=46522
FIRST_EXIT=124

```

New bounded task 55906c299f2846b3b817eb10547927ce, state running, exit null at observation.
```text
CONTROL_ROOT=/workspace/g3-s1-first-memory-control-20261210.STi0ln
AVAILABLE_KIB=18902416
               total        used        free      shared  buff/cache   available
Mem:           20000        1541         795           2       17941       18459
Swap:           8192          32        8159
real-time non-blocking time  (microseconds, -R) unlimited
core file size              (blocks, -c) 0
data seg size               (kbytes, -d) unlimited
scheduling priority                 (-e) 0
file size                   (blocks, -f) unlimited
pending signals                     (-i) 79959
max locked memory           (kbytes, -l) 65536
max memory size             (kbytes, -m) unlimited
open files                          (-n) 1024
pipe size                (512 bytes, -p) 8
POSIX message queues         (bytes, -q) 819200
real-time priority                  (-r) 0
stack size                  (kbytes, -s) 8192
cpu time                   (seconds, -t) unlimited
max user processes                  (-u) 79959
virtual memory              (kbytes, -v) unlimited
file locks                          (-x) unlimited
MEMORY_CONTROL_START

```

Do not mark acceptance without exit 0, MEMORY_CONTROL_FIRST_PASS, standard axiom report and object hash. Poll this one task first. If still fails, stop variants on this worker: require operator/runtime recovery or genuinely compatible alternate environment. No new S1/F closure, no numerical coverage. Existing binary archive and accepted replay proofs preserved, original module build and complete provenance/independent kernel review remain open.
