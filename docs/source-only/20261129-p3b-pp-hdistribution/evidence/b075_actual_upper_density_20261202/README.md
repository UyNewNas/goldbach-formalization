# Phase I b=3/4: the actual upper bound with an explicit density constant

Base: `UyNewNas/goldbach-formalization`, branch
`codex/line-b-m001-actual-s1-20261201`, commit
`f63b9a65f0367cf8cd999dab720a8f8ba22c5611`.

Active goal: the separately authorized Phase I existence theorem at
`b=3/4`, with the original counting function and a strictly positive
same-normalization count margin. The frozen 2026-11-06 formulas and
the later extreme-exponent target retain their original meanings.

**New Phase I terminal/root closures: 0. New frozen F-root closures: 0.**
This change makes the existing actual upper proof consume any positive
density constant once its bound is certified for the same actual policy.
Its density and actual signed-distribution premises remain unproved inputs.

## Exact mathematical source and consumer

The frozen source is `UyNewNas/chen-imbalanced-semiprimes`, commit
`b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/argument.tex`, blob
`90234d94460f1d7d59982635d7bf54c9b19250da`.
The positive-product passage and `eq:current-bad-bound` derive

\[
\limsup_{N\to\infty,\,2\mid N}\frac{B_b(N)}{H_N}
\le K J_b=K\log(1/b)
\]

from the density bound and signed prime-product estimate for the same
actual physical coefficient. These are the statement anchors of
F045/F050, not a replacement meaning for their original locked claims.

The existing final consumer
`CurrentMainTheorem.eventually_real_transfer_of_bounds` already accepts
arbitrary `c`, `k` and a strict margin. It can use
`b=3/4`, `c=c'`, `k=K'*log(4/3)` once those actual bounds are supplied.
No new final counting framework is introduced.

The compact upper consumer instead hardcoded `currentK` in both its
actual density premise and its conclusion. Its projected-order
parameter named `K` is a different quantity: the modulus-support
multiplier in `q <= K*N^theta`. Reusing that argument for the density
constant would not change the required density bound.

## Necessary change

The five proofs on the existing actual upper path now expose one
positive `densityConstant`. Their original `currentK` theorem headers
are preserved verbatim; their proofs instantiate the same generalized
proofs at `currentK`.

| Canonical proof | Role |
|---|---|
| `P3BSmoothOuterBudget.eventually_RealB_le_actual_smooth_budget_of_density_constant` | Actual smooth mass times actual density, with the three independent error payments |
| `P3BUpperWallTerminal.eventually_RealB_le_densityConstant_log_of_actual_smooth_upperWall_suppliers` | One precision and width compatible with the physical walls and roughness gap |
| `P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_actual_smooth_logCube` | Reuses paid physical walls and the existing log-cube absorption |
| `P3BProjectedUpperTerminal.eventually_RealB_le_densityConstant_log_of_actual_projectedOrders` | Reuses projected-order signed estimates; keeps support-cap K separate |
| `P3BActualRetainedModeUpperTerminal.eventually_RealB_le_densityConstant_log_of_compact_retained_modes` | Actual compact policy, cap, rho, chart/order/block pairs and retained Fourier modes |

The last theorem concludes

\[
\forall \tau>0,\quad \text{eventually even }N,\qquad
B_b(N)\le(K_{\rm den}\log(1/b)+\tau)H_N.
\]

Its density hypothesis is exactly the original one with
`currentK+delta` replaced by `densityConstant+delta`. Its `hModes`
hypothesis, actual policy and all quantifier orders are unchanged.
The support multiplier in the actual compact proof remains 1.

The finite leaf
`P3BSmoothOuterUpper.RealB_cast_le_actual_smooth_outer_density_add_PP`
already has no fixed density constant and is reused. The main-term
budget becomes

\[
(\log(1/b)+\delta)(K_{\rm den}+\delta)+3\delta.
\]

The three independent additive payments are the signed PP error, the
sieve ceiling and the half-product cutoff plus one. The proof chooses
`delta=min 1 (tolerance/(densityConstant+log(1/b)+5))`; positivity and
`delta^2<=delta` give the same final tolerance bound. No error allowance
or physical boundary term is removed.

The other smooth-terminal branch retains its original currentK statement.
Its unchanged `P3BSmoothOuterTerminal` consumer compiled successfully
against the preserved API in the final verification environment.

## Candidate constants and preserved boundaries

The proposed `K'=67619/10000` is a candidate density budget, not a
certified density theorem. At `b=3/4` the interface permits the exact
conditional upper coefficient `K'*log(4/3)`. The matching lower mean
and its re-budgeted `c'`, as well as the strict positive margin, must
still be proved for the same actual data. No scalar feasibility value
is counted as a Lean or arithmetic supplier.

No G19 or All22 numerical-certificate module occurs in this upper
interface's inspected 284-module project import closure. This does
not prove those components unnecessary for the entire Phase I density
or lower argument. Their omission still needs the policy's one-sided
signed-budget justification. All old receipts and original formula
statuses are preserved.

## Hard spectral frontier

The turn also rechecked the complete frozen spectral subsection and
classical-input appendix, the actual current spectral candidates and
the installed pinned analytic dependency sources. The actual
Kloosterman-to-Maass/holomorphic/continuous representation and the
corresponding actual common-m spectral estimate remain missing.

The complete Weil inequality and short-variable Fouvry C2 theorem
found in the dependency are real source proofs, but their types and
ranges do not directly provide F041. In particular the short-variable
route has `nu<=1/10`, its own well-factorable modulus level and
`abs(a)<=x`; the actual medium source allows
`c0*x<=abs(a)<=x^(1+kappa)`. No valid reduction of all required Phase I
occupied families to that narrower range was established.

The accepted beta norm and actual Poisson identity remain reusable.
The scalar `SpectralReturn25` comparison does not contain the actual
kernel and cannot supply its spectral bound. The hard-cut and reuse
reports preserve the precise permitted external-input boundary.
No new spectral wrapper, axiom or external theorem formalization is
introduced by this change.

## Terminal delta

| Field | This checkpoint |
|---|---|
| Active phase/root | Phase I b=3/4 existence with positive actual count margin |
| Formula anchor | Frozen F045/F050 positive-product upper transfer; F041/F043 remain separate open distribution roots |
| Real consumer | Actual compact hUpper, then the existing generic `eventually_real_transfer_of_bounds` |
| Missing premises before | Actual density at a selected K'; hard actual signed-mode/PP estimates; fixed-currentK upper interface; actual lower mean and strict margin |
| Reused suppliers | K-free finite physical upper bound; original mass and paid wall estimates; actual mode/projected-order and proper-power reductions; generic final transfer |
| Necessary progress | One canonical density-constant proof chain, with all original currentK declarations retained as instances |
| New certified numerical coverage | 0 |
| Missing premises after | Actual same-policy density at K'; actual retained-mode/PP estimates and their spectral ancestor; matching lower mean and strict margin |
| Root closed? | No; conditional interface acceptance is separate from hUpper and the counting root |
| Next indispensable mathematics | Actual common-m spectral estimate and its return to the required physical family; certify the selected density/lower budgets on the same coefficients |

## Focused import boundary

The verification environment starts from the already committed
`Part3DistributionTargets` overlay (Git blob
`296ba221e4ee57fbfcd1ec31f0f91cfb61991662`). A single explicit import of the
focused `PanProductGridRanges` below restores an original transitive
growth helper used by both `Part3ProperPowerLogSaving` and
`P3BActualSmoothRoughCutoff`. Every original mathematical declaration
is unchanged. `distribution_import_binding.json` records the precise
before/after source binding. The earlier diagnostic import edit is not
a new project contribution and is not the final acceptance environment.

Four added declaration-subset overlays preserve the original full names,
types and bodies of `Part3.roughChartCutoff`, the small-prime-product
arithmetic, the actual rough one/Moebius slots and their norm/indicator
facts, and `eventually_const_mul_rpow_le_rpow`. Together they retain five
definitions and nine existing elementary lemmas. The last helper has the unchanged
statement that, for any real C and alpha < beta, eventually
`C*N^alpha <= N^beta`; it does not require the Pan analytic stack.
Their original blobs, declaration-block hashes and overlay hashes are
recorded in `overlay_binding_manifest.json`,
`pan_growth_overlay_binding.json` and `rough_slots_overlay_binding.json`.
The last supplement records the final CharacterLift subset expansion;
the earlier CharacterLift hash is a pre-expansion snapshot, not the
final compiled source. `verification.json` identifies every final source.

The additional rough-slot subset was required by the unchanged
`P5ActualRoughHeathBrownWords` consumer. A bounded code-reference scan of
the remaining 22 original modules checked 202 omitted public declarations
and identified exactly the five restored rough-slot APIs. The two support
lemmas were not needed and were not copied. `roughOne_mul` is already a
local theorem in that unchanged consumer, so no replacement was created.

These are partial modules. Acceptance of those retained declarations
does not certify the omitted analytic SW results or the full original
parent modules. No original root SW module is modified. The binding
manifests are immutable pre-build snapshots with `compile_status` set
to `UNCOMPILED`; final successful compile and replay results are recorded
separately in `verification.json` and the compiler receipts it indexes. Imported cached objects
are individually inventoried, but this checkpoint does not claim a
clean whole-project build or fresh replay of every import.

## Evidence

`density_constant_review.md` records independent source review and
the byte-identical old declaration headers. `terminal_cut_audit.md`
records the actual Phase I final consumers and required family cut.
`hard_spectral_cut_audit.md` and `spectral_reuse.md` record the analytic
frontier without claiming newly proved spectral estimates.

The final targeted acceptance job was
`0df3f12cd7c345a2a0bc87a3cb6acf7a`: exit 0, with an untruncated log.
It resumed only successful, hash-matched checkpoints from earlier jobs.
The successful original baseline completion job was
`1f73225c92d74e63851f2c6cea5fb222`.

| Gate | Actual result |
|---|---|
| Original five baseline targets | PASS, with original source bytes retained |
| Necessary baseline source compilation sequence | 114/114 PASS, using the documented imported environment |
| Five modified upper modules | COMPILED_LOCAL |
| Unchanged `P3BSmoothOuterTerminal` consumer | PASS |
| Exact b=3/4, K'=67619/10000 conditional instance | PASS |
| Eleven old/new/instance target axiom reports | TARGET_AXIOM_AUDITED; only propext, Classical.choice and Quot.sound |
| Five edited modules plus four declaration subsets and DistributionTargets | 10/10 MODULE_KERNEL_REPLAY_PASS |
| Literal source placeholder/unsafe scan | PASS for all ten final modules and the audit file |
| Clean whole-project build / fresh replay of every import | Not claimed |
| New Phase I terminal closures / new original frozen F-root closures | 0 / 0 |

The first acceptance job completed all five edited compiles, the unchanged
consumer and eleven target axiom reports. Its overall script then failed
on an incorrect expected checker-output sentence, after a successful first
module replay. The next job replayed the other four edited modules and
stopped on the checker's lookup of a symlinked overlay object. The final
job accepted only the recorded successful substeps, materialized exact
stage-owned overlay object bytes, and replayed the remaining five modules.
These infrastructure/script failures are retained separately from accepted
substep evidence. No Lean proof source was changed during these repairs.

`verification.json` indexes the actual compiler, target-axiom, module-replay,
source/object-family and imported-environment receipts. The final source
hashes are also listed in `final_source_manifest.json`. The evidence does
not upgrade unproved density, signed-distribution or terminal premises.
