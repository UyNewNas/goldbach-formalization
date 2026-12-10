# G3 S1 compiler migration availability and instrumented single-theorem run — 2026-12-10

Base 09ca1645d830b45ed26156c979591eff417a50de. Alternate Workspace Compile 27f68009 system_info request failed: UNAVAILABLE, MCP SSE probe returned 429. No alternate compiler version, cache identity or availability confirmed. No migration, no shared cache mutation, no G19/C changes.

Existing original First.lean (actual_prime_test_eq_sum_atoms) SHA256 45ada5f7f78e0e2efa6c19032fdd7264f9f41516aba1e4fb419a8b73d124247f and AtomPrimeLimit.olean SHA256 88537cb7c02c00bed6f65f577585b95ba1d71c87df5c63a77435efdb5691312f checked. Single instrumented run 4b41218dc73745c980b868fa0229c71b, /workspace/g3-s1-first-telemetry-20261210.JHkkSP, 2 CPUs, 6144 MiB, outer limit 270s, process deadline 240s, single Lean thread. No separate repeated import probe, no rebuild of prefix or changes to mathematical statement. Samples show high system CPU consumption, increasing read counters and resident memory; does not establish kernel syscall root cause or a theorem error. Status at observation running, exit null. Do not count acceptance without terminal exit 0, FIRST_PASS, clean original axiom report and object hash. No new finite coverage or S1/F closure from pending execution.

## Actual output at observation
```text
TELEMETRY_ROOT=/workspace/g3-s1-first-telemetry-20261210.JHkkSP
/opt/lean/bin/lean
/opt/lean/bin/lean
FIRST_SINGLE_START
SAMPLE elapsed=0s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 R          00:00 00:00:00  0.0 10900 1209872 -
utime_ticks=0 stime_ticks=0 minflt=1046 majflt=0
rchar: 14836
wchar: 50
syscr: 27
syscw: 1
read_bytes: 45056
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	   10900 kB
Threads:	1
voluntary_ctxt_switches:	2
nonvoluntary_ctxt_switches:	0
SAMPLE elapsed=10s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         00:10 00:00:10 98.4 142160 4789348 futex_do_wait
utime_ticks=43 stime_ticks=987 minflt=4333 majflt=0
rchar: 145236
wchar: 51
syscr: 1479
syscw: 2
read_bytes: 45056
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  142224 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=21s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         00:20 00:00:20 98.3 224468 5096744 futex_do_wait
utime_ticks=79 stime_ticks=1955 minflt=7548 majflt=0
rchar: 367172
wchar: 51
syscr: 4001
syscw: 2
read_bytes: 45056
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  224468 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=31s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         00:30 00:00:30 98.3 349648 5737048 futex_do_wait
utime_ticks=133 stime_ticks=2885 minflt=11778 majflt=0
rchar: 652644
wchar: 51
syscr: 7245
syscw: 2
read_bytes: 45056
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  351272 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=41s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         00:40 00:00:40 98.5 599988 6816012 futex_do_wait
utime_ticks=249 stime_ticks=3790 minflt=21354 majflt=6
rchar: 1272164
wchar: 51
syscr: 14285
syscw: 2
read_bytes: 2568192
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  599992 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=51s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         00:50 00:00:50 98.1 606236 6841288 futex_do_wait
utime_ticks=256 stime_ticks=4747 minflt=21590 majflt=73
rchar: 1291172
wchar: 51
syscr: 14501
syscw: 2
read_bytes: 23724032
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  606236 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=61s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         01:01 00:01:00 98.3 609452 6859760 futex_do_wait
utime_ticks=265 stime_ticks=5746 minflt=21735 majflt=122
rchar: 1303580
wchar: 51
syscr: 14642
syscw: 2
read_bytes: 40976384
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  609452 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=71s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         01:11 00:01:09 98.3 613012 6883944 futex_do_wait
utime_ticks=272 stime_ticks=6719 minflt=21923 majflt=189
rchar: 1319860
wchar: 51
syscr: 14827
syscw: 2
read_bytes: 62267392
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  613012 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=81s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         01:21 00:01:21 99.9 613316 6897192 futex_do_wait
utime_ticks=284 stime_ticks=7821 minflt=21937 majflt=194
rchar: 1321092
wchar: 51
syscr: 14841
syscw: 2
read_bytes: 72376320
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  613316 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=92s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         01:32 00:01:31 99.2 613956 6915412 futex_do_wait
utime_ticks=284 stime_ticks=8893 minflt=21968 majflt=207
rchar: 1323820
wchar: 51
syscr: 14872
syscw: 2
read_bytes: 87531520
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  613956 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=103s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         01:43 00:01:41 98.7 616120 6932844 futex_do_wait
utime_ticks=289 stime_ticks=9884 minflt=22058 majflt=243
rchar: 1331740
wchar: 51
syscr: 14962
syscw: 2
read_bytes: 106070016
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  616120 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=113s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         01:53 00:01:51 98.7 620180 6983688 futex_do_wait
utime_ticks=289 stime_ticks=10875 minflt=22238 majflt=314
rchar: 1347492
wchar: 51
syscr: 15141
syscw: 2
read_bytes: 148066304
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  620180 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=124s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         02:03 00:02:01 98.1 631636 7056180 futex_do_wait
utime_ticks=298 stime_ticks=11828 minflt=22767 majflt=415
rchar: 1387532
wchar: 51
syscr: 15596
syscw: 2
read_bytes: 200921088
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  631636 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=134s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         02:13 00:02:11 98.5 642868 7114460 futex_do_wait
utime_ticks=301 stime_ticks=12881 minflt=23255 majflt=530
rchar: 1425020
wchar: 51
syscr: 16022
syscw: 2
read_bytes: 236748800
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  642868 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4
SAMPLE elapsed=145s
    PID STAT     ELAPSED     TIME %CPU   RSS    VSZ WCHAN
     16 Sl         02:24 00:02:21 98.1 646452 7144680 futex_do_wait
utime_ticks=301 stime_ticks=13875 minflt=23436 majflt=595
rchar: 1439892
wchar: 51
syscr: 16191
syscw: 2
read_bytes: 266289152
write_bytes: 0
cancelled_write_bytes: 0
VmRSS:	  646452 kB
Threads:	5
voluntary_ctxt_switches:	3
nonvoluntary_ctxt_switches:	4

```

## Resume gate
Poll this existing task before scheduling anything. If it terminates without proof receipt, do not repeat on same worker; identify an available compatible worker or repair underlying runtime/storage issue with explicit operator support. Retain existing actual continuous integral and lifted atom test replays. No original module build, complete provenance or independent kernel acceptance asserted.
