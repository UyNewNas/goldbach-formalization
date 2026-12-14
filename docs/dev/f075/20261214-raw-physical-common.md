# F075 V4 — same-history raw-to-physical handoff

Date: 2026-12-14

Branch: `codex/f075-v4-each-20261214`

## New Lean consumer

`ImbalancedChen/F075V4RawPhysicalCommon.lean`

Main declaration: `exists_f075_raw_physical_common`.

This is a same-history composition, not a new sieve estimate. It consumes:
- `exists_f075_raw_common_history_witness` for the original first-start and restored second-start policies;
- `F075RestoreSeparation Th m e rho` for the actual sourceBank restoration boxes and finite fourth/fifth cells;
- `exists_originalLowerSource_common_physical_density` for the physical coefficients on those exact same tables and rho;
- the raw first-cube compact-uniform source certificate;
- the exact six-slot ordered small-last-coordinate tail limit.

## Shared parameters and loss accounting

The raw history is selected with reserve `delta/2`. It fixes `Ta, Th, m, e, rho`, with `Ta.start=.first`, `Th.start=.second`, equal coarse epsilon, the original sourceBank history, and the restoration-separation certificate.

The existing physical supplier then chooses one `epsilon < min(1/10000, epsilonMax)`. For the already fixed `Ta,Th,m,e,rho`, it chooses one `tau` used for both starts, satisfying

`0 < tau ≤ tauMax` and `tau ≤ ordinaryNu * epsilon^2 / 10000`.

It supplies, on the same actual policies and coefficients:
- divisor-sum minorants for both starts;
- absolute coefficient bounds `|physicalA q|, |physicalH q| ≤ 1`;
- strict support `q < N^(299/500)` for both coefficients;
- the weighted physical density estimate with a `delta/2` loss.

The raw history supplies the other `delta/2` loss. Subtracting the two reserves gives the single output:

`(lowerGainFullRestoredBaseline Sa Sh - delta) * singularSeries N / log N ≤ 3 * physicalDensitySum carrierA physicalA + physicalDensitySum carrierH physicalH.`

The original 3:1 multiplicity is retained. The restored second-start policy is not replaced by a separately selected bank or table.

## V4 raw evidence carried by the certificate

The new `F075RawHistoryCertificate` retains:
1. ordinary-root reserve;
2. six-integral approximation to the original grouped full history;
3. normalized six-stage gain limit;
4. finite mixed-six-source approximation and raw lower-bound threshold;
5. first-cube odd-source uniform convergence on `[3,4]`;
6. the exact six-slot ordered small-last-coordinate tail limit at `h=19/125`.

The separate restoration-separation certificate is also returned by the main theorem.

## Scope boundary

This closes the same-history raw-to-physical composition as a Lean source candidate, conditional on the caller supplying `epsilonMax` and `tauMax`. It does **not** close F075.scale.rev1: the required `m0` must still be derived from all valid cover0 labels and the W initialization margins, then used to set `zeta < m0/256`, `sigma=zeta/2000`, `epsilonMax=min(10^-4,zeta/(1000*ordinaryNu))`, `J=ceil(Lambda/(ordinaryNu*epsilon^2))`, and `tauMax=m0/(256*(J+2))`. The link proving `q0` and `alpha0` are within `m0/256` of 1 must also be bound to the actual local scale. The whole locked F075 formula is not ACCEPTED, nor is any F043 signed prime-progression estimate or final Chen count. The physical density conclusion is exactly the coefficient-level output; no prime-sequence mean is inferred from it.

## Validation

Static scan: no `sorry`, `admit`, `native_decide`, `unsafe`, or new `axiom` declarations.

Strict compilation has passed for `F075V4RawRev1.lean` in an isolated Lean 4.33.0-rc1 environment with `-DwarningAsError=true`; its Dini, first-cube, and `1<s` uniform declarations have clean axiom output (only `propext`, `Classical.choice`, `Quot.sound`). The new raw-to-physical consumer and the raw.rev2/restore-separation modules are still source candidates: their transitive P5 source `.olean` dependencies are absent from the available compiler cache, so no full strict compile or independent kernel replay is claimed for them.
