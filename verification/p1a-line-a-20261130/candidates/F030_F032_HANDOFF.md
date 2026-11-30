# F030 → F032 — source-only handoff (2026-12-01)

## Status

Accepted base: `fe3c920881a536e2719014e50f1d2748c0dc600a`.
The accepted F030 terminal is `P1Full87ActualIntegralGain.exists_ordinary_source_gain`.
This round could not run Lean: P1 32GB, Workspace and P2 private compiler sessions returned Session terminated; the independent Cloud Compile probe returned HTTP 429. The local working container has no Lean executable. **No new module, theorem or locked formula is accepted; MANIFEST.json is deliberately unchanged.**

## Exact source-only consumers

- `ImbalancedChen/P1Full87ActualPhysicalGain.lean`: apply `exists_actualSmallRoughRho_density_le_full_reserve` to the same complete `policy (width r) n d m N f`, and combine it with the already accepted ordinary terminal. Use eps/2 for each estimate, beta before all later parameters, and max of the two N thresholds. This is a one-policy projection, not an assumption that the finite signed saving is positive or that a different tree has the same coefficients.
- `ImbalancedChen/P1Full87ActualArchivedGain.lean`: consume the original `P4AOriginalFull87SavedGain.original_eight_slot_sum_le_integral` in the exact accepted actual ordinary terminal. This original archive supplier is a source candidate, **not authenticated by this branch's manifest**. Its dependency chain must be verified before the new terminal can be credited. The two new consumers are isolated; do not import the numeric bank into the positive-presieve proof.

## Exact rational cross-check (Python Fraction; not Lean)

Frozen manuscript: `b09e5791235ea2249ebc100db9d728251b276efa`, `paper/release-20261106/en/numerical-appendix.tex`, upper density table; `sieve-appendix.tex` sv:eighth-density and sv:finite-realization. Locked F030, F032, F034–F037.

| Slot | Q96 numerator | floor(10^14 * numerator / 2^96) |
|---:|---:|---:|
|15|74558208451675327462975|94105689|
|16|1222997719565324892497827|1543640141|
|17|467454156274267811817033|590010094|
|18|1033407531585213315823239|1304343681|
|19|283388722705335806564439|357686854|
|20|29501230015891355325630|37235787|
|21|77410436074156865471|97705|
|22|481322793305152847935|607514|

Base 87-source total (15–20) = 3111307568597708509491143 / 2^96.
Refined total (15–22) = 3111866301827087819204549 / 2^96.
All eight floors equal the original readable manuscript table.
The last two values replace the lower certificate for the same original source at global index 41. The adopted ascending radial source is global index 7 and is counted once.

Rounded U0 upper numerator: 680932614173843 (denominator 10^14).
Rounded All22 lower numerator: 4761400066826 (same denominator).
Rounded E_up,14 = 676171214107017 / 10^14.
Exact difference K - E_up - 2u =
71229286727542131248758574547050908572431 /
737956775481100613973390309549676607569920000000
> 9.6522e-8.
Rounded E_up,14 reserve leaves 9.6522171957901773616e-8.
These are checks of published rational endpoints, not validation of each underlying geometry/moment witness.

## Shortest dependency path after compiler recovery

1. Compile PhysicalGain independently in the previously accepted overlay, using the existing pinned `ActualFirstExitDensityProjection`. Kernel-replay and inspect axioms of the terminal. This does not by itself supply the complete physical coefficient realization.
2. Authenticate the concrete archive integral providers (reuse existing accepted evidence if present):
   - 42 selected rows: `P4AOriginalFull87ArchivedIntegralRows.paid_cell_le_integral` (14+15+13).
   - Stage18 and 57 total: `P2OriginalSaving18UnequalIntegral.original57_archived_cell_le_integral` (unequal-parent 15 plus 42).
   - Stage20 29 cells: `P2OriginalSaving20FirstFailureIntegral.original_archived_cell_le_source_integral`.
   - Stage15 radial: `P2OriginalSaving15RadialFastIntegral.original_radial_archived_cell_le_source_integral`.
   - Winner9 seed: `P4AOriginalFull87SeedRefinements.refined_seed_le_integral`.
   - Final sum: `P4AOriginalFull87SavedGain.original_eight_slot_sum_le_integral`.
3. Inspect and remove the obsolete chronology dependency of `P4AOriginalFull87ArchivedIntegralRows` before rebuilding its numeric chain. Its first import `P4AOriginalFull87ActualGain` is only needed for the legacy terminal `exists_original_archived_ordinary_gain` and transitive imports; the current numerical proof uses `P4AOriginalFull87SourcePrimeTests` for cellIntegral. Use the current accepted source module plus the directly needed numerical providers. Preserve legacy consumers if they still require the old statement; don't silently alter the accepted tree. Then compile ArchivedGain using the real saved-slot supplier, not a hypothesis of an unspecified numerical gain.
4. Use the exact chronological telescope for G1–G22; choose the full parent family maximum, not parent + child sum; keep both budgets u separate. The presieve inequality above is applied once to the final policy, not to each of 22 terms. Remaining OriginalData fourth/fifth actual archive instantiation and same-coefficient arithmetic licenses are explicit unresolved dependencies of F032/F037.

## Reproduce once compiler returns

From the accepted overlay (previous location `/workspace/p1a-line-a-20261130/changed-parent-range-next`, recheck actual availability):
copy candidates into the matching `src/ImbalancedChen` only after resolving imports, use the pinned `LEAN_PATH`, then `lean -j1 -DmaxRecDepth=100000 -DmaxHeartbeats=4000000 --root="$D/src" -o "$D/lib/ImbalancedChen/<module>.olean" "$D/src/ImbalancedChen/<module>.lean"`. Replay with `leanchecker ImbalancedChen.<module>` and `#print axioms` of each terminal. No ordinary compile or independent replay was executed on these candidates this round.
