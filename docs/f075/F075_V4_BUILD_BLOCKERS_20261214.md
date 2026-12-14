# F075 V4 build receipts and dependency isolation — 2026-12-14

## Actual CI receipts

Source pin d2efe1cf2eb87f2390ac6c5a5c7686eacca401a8:
https://github.com/UyNewNas/goldbach-formalization/actions/runs/49211066232
(job 151395481197). Lake build failed, and both final axiom audit and
leanchecker steps were skipped.

Two primary missing-source errors:
- MathlibNt.Wu2008DoubleSieve.ReboxingSorted, imported by
  P2EnhancedSortedDwellMerge, unavailable at the pinned goldbach
  dependency 09b97db5764ade1246bfb77206baa1b124760958.
- ImbalancedChen.F073Auto.Final, imported by
  P5OriginalSourceBankCertifiedGain, absent in the tested branch and
  the tested mainline-c/dev/short refs.

The remaining bad imports in this run are downstream consequences.
The old run 49204980273 also failed, additionally importing the
downstream F089 numerical endpoint (not part of the core).

The newer log explicitly reports successful individual Lake builds for
F075V4HistoricalWallMass (05:11:53Z), F075V4RawRev1 (05:12:00Z),
F075V4RestoreGateReserve (05:12:05Z), and F075V4ScaleParameters
(05:12:09Z). These are build receipts, not full-root kernel replay.

## Dependency corrections

289e916939da6cbab2ba6a9d1971495f6496bc00 replaces an unused
P2OriginalLowerWOwnerCandidate import in P5OriginalLowerSourceTable with
the explicit compact trace binding. It does not modify the W branch,
geometry, or selected cap; it does not restore or certify the separate
missing sorted-reboxing dependency.

Separate the analytic declarations of LowerSourceRestore,
LowerGainFullRestore and LowerGainBaseline into their Core modules.
Retain their original numerical endpoints in the original modules.
Static comparison of the declaration names: 14 original declarations,
14 preserved, no missing or duplicated names across these three splits.
The raw limit and raw common history now consume the analytic Core
modules. The certified physical endpoint explicitly imports the
numerical baseline consumer. No numerical lower bound is assumed.

At pin e2de4dae27e991dc3f17d852cc111fcec8499ff2:
- F075V4CoreAcceptance: 72 type checks and 72 axiom queries.
- F075V4Acceptance: original 76 type checks and 76 axiom queries.
- F075V4S1Acceptance: separate downstream root unchanged.
- CI first builds the analytic/physical root, executes it with
  warningAsError, independently replays it, then requires the real
  F073 certificate source before building/replaying the full root.
- Latest CI run 49223448446: pending at inspection.

The original numerical F073 endpoint and all its consumers remain
obligations. The core root is a diagnostic/partial proof target,
not a weakened substitute for full acceptance. The full all-rank
wall estimate still has the fixed-presieve quantifier restriction;
this round does not resolve the subsequent parameter dependence.
No F075 acceptance status is promoted.
