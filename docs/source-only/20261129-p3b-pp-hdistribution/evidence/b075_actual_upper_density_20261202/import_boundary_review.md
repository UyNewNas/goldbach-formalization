# Phase-I actual upper: final import boundary review — 4 subsets, 5 definitions and 9 existing lemmas

Current status: **SOURCE_REVIEWED / UNCOMPILED** for this source-binding
record. The final scope is **four declaration-subset overlays containing
five existing definitions and nine existing lemmas**, plus **one added
import** in the existing complete `Part3DistributionTargets` focused
overlay: five final Lean source files in total. New mathematics and new
F roots remain zero.

The initial review and first two rough-cutoff subsets, the subsequent
Pan-helper recovery, and the final rough-slot/HB recovery are retained
below in their historical order. Earlier counts describe those earlier
snapshots. In particular, the old CharacterLift source hash `fa8a307…`
is superseded by final hash `e18bcb35…`; only the final table in the last
addendum defines the current source set. The immutable generation
bindings remain UNCOMPILED; actual compiler/type/axiom/replay receipts
are managed separately by root and are not asserted by this source review.

No P2 job or Lean compilation was performed by this child, and no original
heavy parent source or mathematical declaration was modified. Commit reviewed:
`f63b9a65f0367cf8cd999dab720a8f8ba22c5611`.

## Exact current consumer

File:
`docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BActualSmoothRoughCutoff.lean`.
Git blob: `2a1a2ade0b4ab9f2d3b8be6c9cd25759651cecf7`.

Its actual required symbols from the two problematic imports are:

| Import | Symbols used by this consumer | Nature of use |
|---|---|---|
| `ImbalancedChen.Part3RoughAuxiliarySWChartBudget` | `ImbalancedChen.Part3.roughChartCutoff` | The exact cutoff definition; unfolded in the elementary eventual roughness proof |
| `ImbalancedChen.Part3RoughSlotCharacterLift` | `smallProduct`, `rough_predicate_iff_coprime` in `ImbalancedChen.Part3.RoughSlotCharacterLift20261026b` | Actual finite small-prime product and its coprimality dictionary |

The consumer does **not** call `uniformAuxiliarySW_of_chart_mellin_totalVariation`,
the largest-prime SW estimate, any prime SW theorem, `roughCharacter`, or
`rough_twists_LSeriesSummable`. Its eventual chart theorem is proved directly
from the actual chart-coordinate bounds and elementary logarithm/power growth.

Both imports nevertheless supply names actually referenced by its declaration
bodies. **There is no legal direct deletion or replacement with Mathlib alone
while keeping all definitions in their current modules.**

## The upstream imports are genuine in their own modules

`ImbalancedChen/Part3RoughAuxiliarySW.lean`, blob
`40f6c79970ff344ac1876bd0e0c2099843827a92`, calls
`MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.primeSW_reciprocal_totient`
in `auxiliarySWError_norm_le_large_modulus`. Its import of
`LiLiuFouvryPrimeSWLarge` must not simply be removed.

`ImbalancedChen/Part3RoughAuxiliarySWPrimeFactor.lean`, blob
`9da5b021663b4e14607a80967474f00b85497335`, uses `primeSWBeta`,
`primeSWInterval`, and `primeSW_uniform_eventually`. In particular
`eventually_norm_auxiliarySWError_primeIndicator` obtains the actual uniform
prime SW estimate and is consumed by the public rough-prime-factor theorem.
Its import of `LiLiuFouvryPrimeSWUniform` must not simply be removed.

`ImbalancedChen/Part3RoughAuxiliarySWChartBudget.lean`, blob
`b5ccf10630fbe8550bbd8303e524e53b2a9afd78`, defines `roughChartCutoff` before
the actual variation/SW theorem. The latter genuinely consumes
`uniformAuxiliarySW_of_chart_mellin_slot` and must retain its original analytic
import.

`ImbalancedChen/Part3RoughSlotCharacterLift.lean`, blob
`2451d36f89f3c3ce124b881bc36e4f1d755839cb`, starts with the elementary
small-prime product declarations and later uses `roughOneSlot`,
`roughMoebiusSlot`, their support/norm facts, and character/L-series facts.
It must retain the rough-slot definition supplier for those later results.

## Existing-overlay check

The exact HEAD recursive Git tree has 3,008 entries and is not truncated.
It has no same-name focused overlay for `Part3RoughAuxiliarySW`,
`Part3RoughAuxiliarySWChartBudget`, `Part3RoughSlotCharacterLift`,
`Part3RoughAuxiliarySWPrimeFactor`, or `Part3RoughAuxiliarySWChart` under
`docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/`.
Direct HEAD reads returned 404 for those five paths. This check is complete
for those exact module names. The already existing `Part3DistributionTargets`
focused import overlay, blob `296ba221e4ee57fbfcd1ec31f0f91cfb61991662`, is
present and should be reused independently; it does not supply the rough
definitions above.

## Preferred scoped cut: focused declaration subsets

For the root's stated scope—verify the current **conditional actual hUpper**,
not the complete rough-SW parent modules—two focused declaration-subset
overlays are smaller than canonical relocation across the existing modules.
Classification: **INTEGRATE_OR_REUSE / VERIFICATION_ONLY**, new mathematics 0.

| Focused module | Immutable original excerpt | Retained namespace and declarations |
|---|---|---|
| `Part3RoughAuxiliarySWChartBudget` | root source blob `b5ccf10630fbe8550bbd8303e524e53b2a9afd78`, lines 19–22 | `ImbalancedChen.Part3`; the exact `roughChartCutoff` comment, type and definition body |
| `Part3RoughSlotCharacterLift` | root source blob `2451d36f89f3c3ce124b881bc36e4f1d755839cb`, lines 19–56 | `ImbalancedChen.Part3.RoughSlotCharacterLift20261026b`; the exact two definitions and five elementary theorems through `rough_predicate_iff_coprime` |

Each overlay can import the cached standard `Mathlib` module, retain the
original `noncomputable section`, `open` directives and namespace, and include
the original excerpt **verbatim**. No alternative coefficient, assumption,
definition or proof is needed. The actual `P3BActualSmoothRoughCutoff` source
then needs no change. Its current imports resolve to these explicitly recorded
focused files in the isolated build.

Acceptance must record the original file/blob, precise declaration subset,
verbatim excerpt hash and full target compile/replay/axiom evidence. These
partial modules are not a claim that the original full ChartBudget or
CharacterLift module—or their omitted SW/L-series results—has been checked in
this build. Keep the full root sources unchanged. If the actual upper path
requires another original declaration, the compiler must expose that dependency;
do not substitute a new hypothesis or a new definition to satisfy it.

This gives two new focused files, zero changes to mathematical declarations,
and zero changes to the actual caller. It cuts the unused prime-SW proof paths
while preserving the conditional actual `hModes` interface in full. Root owns
the real verification gate.

### Generated artifacts after admission

Directory: `/workspace/scratch/fce635802a52/b4_phase1/overlays/`.

| File | SHA256 |
|---|---|
| `Part3RoughAuxiliarySWChartBudget.lean` | `982f88679ef349ea0adc2bad84451214701f5563a2173daa282ce0734420e075` |
| `Part3RoughSlotCharacterLift.lean` | `fa8a30720f11862613c98f3fffe095e6e31261166029152c7f4e9193aecbe4d6` |

The original files were fetched as base64 and their Git blob IDs independently
recomputed before extraction. `manifest.json` records original source hashes,
verbatim retained-block hashes, namespace-context hashes, source line positions
and all eight public full names (three definitions and five existing theorems).
The retained blocks have SHA256
`ce7a441e2ec3ecf34b62c45b0857da2196198e8235c5c916e92befa14092b353`
and `e60effb99153b568d7358f699269819bb7a9e19532bcb186675f763bd13d1d9b`.
The generation manifest records **UNCOMPILED**; the root's later verification
receipt must supply acceptance. No new lemma, theorem hypothesis, mathematical
definition body or F-root closure was introduced.

## Canonical relocation alternative (not selected for this scoped build)

A single canonical lightweight module can contain the **unchanged existing**
public declarations below, with their existing fully qualified names:

1. `ImbalancedChen.Part3.roughChartCutoff` (the original definition body).
2. In `ImbalancedChen.Part3.RoughSlotCharacterLift20261026b`:
   `smallPrimes`, `smallProduct`, `smallPrimes_prime`, `mem_smallPrimes`,
   `smallProduct_ne_zero`, `smallProduct_primeFactors`, and
   `rough_predicate_iff_coprime`.

There are two small-product definitions and **five** existing elementary
theorems in that contiguous group. The actual upper consumer directly needs
the two definitions and the final dictionary; moving the whole contiguous
group keeps one canonical supplier and preserves all old public names.

The old ChartBudget and CharacterLift modules can import this leaf and retain
all their later theorem bodies and genuine SW imports. The actual RoughCutoff
module can then replace its two heavy imports with this one leaf. This is a
module-granularity dependency correction, not a new mathematical assumption,
new proof framework, redefinition, or weakening of an existing theorem.
Mathlib arithmetic/factorization, gcd products, real powers/logarithms and the
used tactics suffice for the leaf; its exact minimal import list still needs
the root's real compiler gate. Starting from the already cached `Mathlib`
environment is mathematically conservative if further import minimization
would distract from the actual endpoint.

Do not duplicate the declarations in both old and new files. Do not remove the
genuine SW proofs from their original chain. The necessary verification is a
byte/body comparison for moved declarations, compilation of the leaf and the
actual upper dependency path, and target type/axiom checks confirming unchanged
actual `hModes`/coefficient hypotheses. Root owns that implementation and gate.

If only a single import replacement were permitted, with neither an explicitly
recorded focused declaration subset nor canonical relocation, the result would
be **BLOCKED_AT_MODULE_GRANULARITY**. The focused subset above is the smaller
authorized path for the present conditional-upper gate.

## Addendum: original Pan helper and shared import recovery

### Why this additional subset is necessary

The root's baseline compile reported an unresolved
`ImbalancedChen.eventually_const_mul_rpow_le_rpow` at
`ImbalancedChen/Part3ProperPowerLogSaving.lean:215`. Reusing the existing
`Part3DistributionTargets` focused import overlay had removed the old
`RestrictedResidueScale` transitive path that previously exposed this
helper. Independent source review found a second actual consumer in
`P3BActualSmoothRoughCutoff.lean:65`. This is restoration of an existing
import dependency; no mathematical assumption or proof is replaced.

The original helper is in `ImbalancedChen/PanProductGridRanges.lean`,
Git blob `bce980ed180c04f7e173093c2ef27266b61bd58e`, at the reviewed commit.
Its entire original file was fetched as base64, decoded, and its Git blob
independently recomputed. Original-source SHA256:
`88b2c972243ba1e33e89a08b6759c16512620751b7c25206dfa4d767bf79466a`.

The retained public declaration is exactly:

```lean
ImbalancedChen.eventually_const_mul_rpow_le_rpow
    (C : ℝ) {alpha beta : ℝ} (hgap : alpha < beta) :
    ∀ᶠ N : ℕ in atTop,
      C * (N : ℝ) ^ alpha ≤ (N : ℝ) ^ beta
```

`C` remains an arbitrary real number; the exponent gap is the original
`alpha < beta`. The source namespace context contains only
`namespace ImbalancedChen`, `noncomputable section`, and `open Filter`;
there are no ambient variables or additional hypotheses. The copied proof
uses real-power growth, the natural-to-real limit, eventual lower bounds,
real-power multiplication, and standard arithmetic tactics from Mathlib.
It does not invoke declarations supplied by the original module's
`ImbalancedChen.PanProductGrid` or `ImbalancedChen.RealHalfProductMassSplit`
imports.

### Verbatim binding and unchanged consumers

The new `PanProductGridRanges.lean` focused subset imports `Mathlib` and
retains the original namespace context, documentation, declaration type,
and proof body byte-for-byte. The original parent remains unchanged and
its other declarations are not supplied or accepted by this subset.

| Bound excerpt | Original lines | SHA256 |
|---|---|---|
| Namespace context | 18–23 | `ae1c6eaceea5aba9d97235d09a3778588337c555f2395a2bbaf162d454bba908` |
| Documentation and declaration, with final blank line | 170–194 | `a0a844b43b19a88fa5e6a928a847275ef05c82709ac09ad97531f113bf3b7905` |
| Declaration type and proof | 173–193 | `516a2e7b38a23827a10492cb2fa95c174306c8bfa8532d7385ca8178d081f2d3` |

Both actual consumers were read independently and their complete source
Git blob IDs were recomputed and matched:

| Unchanged consumer | Original Git blob | Exact helper use |
|---|---|---|
| `ImbalancedChen/Part3ProperPowerLogSaving.lean`, line 215 | `3ef0b28c2d2d5a37b116574eec04b0580ca9c8ef` | `ImbalancedChen.eventually_const_mul_rpow_le_rpow K hθθ'`; `alpha = θ`, `beta = (θ + 1) / 2` |
| `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BActualSmoothRoughCutoff.lean`, lines 65–66 | `2a1a2ade0b4ab9f2d3b8be6c9cd25759651cecf7` | `eventually_const_mul_rpow_le_rpow C (alpha := 1) (beta := ((2 : ℕ) : ℝ)) (by norm_num)` |

The first source has SHA256
`136815a60067b4e7eded3df5f9782b2d0cb3632d3e5da510019a04b6c86b5954`;
the second has SHA256
`e42ace388c80affdeb2f774e426ae44a1325467a7d81ac86897ef1c8f4384188`.
The same fully qualified helper, type, and proof are restored for both.
Neither consumer is changed.

### The shared `Part3DistributionTargets` import repair

Root added exactly one line immediately after the existing `import Mathlib`:

```lean
import ImbalancedChen.PanProductGridRanges
```

Independent byte-level verification removed that one line from the final
focused `Part3DistributionTargets.lean` and recovered the complete original
focused file, with Git blob
`296ba221e4ee57fbfcd1ec31f0f91cfb61991662` and SHA256
`2eb4b81d71a619113e94610711ea95b99ca6f6b3125a64e93d7fc89dc31b02f4`.
Thus all its original bytes, including all mathematical declarations,
remain unchanged; the only change is the explicit shared import.
This file is the existing complete declaration overlay and is not counted
as a fourth declaration subset.

### Pan-recovery snapshot inventory and accounting (historical)

At the Pan-recovery snapshot, all four source hashes below were rechecked.
This is a historical inventory: the CharacterLift `fa8a307…` entry is
superseded by the final rough-slot recovery documented in the next addendum.
Paths are under `/workspace/scratch/fce635802a52/b4_phase1/overlays/`.

| Final file | Existing definitions retained in the subset | Existing lemmas retained in the subset | Final source SHA256 |
|---|---:|---:|---|
| `Part3RoughAuxiliarySWChartBudget.lean` | 1 | 0 | `982f88679ef349ea0adc2bad84451214701f5563a2173daa282ce0734420e075` |
| `Part3RoughSlotCharacterLift.lean` | 2 | 5 | `fa8a30720f11862613c98f3fffe095e6e31261166029152c7f4e9193aecbe4d6` |
| `PanProductGridRanges.lean` | 0 | 1 | `b8f42acab403f685067a387cab861ec56d9b2d4ca01104d3836afbbf9b521e0d` |
| `Part3DistributionTargets.lean` | Existing complete file; one import added | Existing declarations unchanged | `5f7b435147ad272aed0f48ef604f413e415830572f0fb18a53a33dde62f6aa78` |

The three declaration subsets therefore retain **three definitions and six
old lemmas**, nine public declarations in total. The initial two subsets
had three definitions and five old lemmas; the Pan helper accounts for the
one additional existing lemma. **New mathematics: 0. New F roots: 0.**

Bindings are recorded separately in `manifest.json`,
`pan_growth_overlay_binding.json`, and `distribution_import_binding.json`.
This report update does not change those manifests or any Lean source.
Its status remains **SOURCE_REVIEWED**; generation manifests' original
`UNCOMPILED` status is not rewritten by this source audit. Actual
compilation, target-type checks, axiom checks and replay must be supported
by the root-managed compiler receipt for this final source set. None of
these focused subsets constitutes acceptance of its full original heavy
parent module or omitted analytic results.

## Final addendum: actual rough slots and bounded HB consumer closure

### Actual compile obstruction and bounded admission

The root-managed baseline compile later reached module 93,
`ImbalancedChen/P5ActualRoughHeathBrownWords.lean`, and exposed genuine
remaining uses of the original rough-slot API. The earlier CharacterLift
subset was sufficient for the chart cutoff consumer but omitted APIs used
by the actual rough-filtered Heath–Brown coefficient path.

The independently read module-93 source has Git blob
`6ba7add390bbb457567ab4aba8b52f5bfc050324` and SHA256
`103424a6bcab29150c4d2dcb6e552bd845fc13ab675afb0eef57d15be529986b`;
its blob was recomputed and matched. Its `roughOne_mul` is an existing
local theorem whose proof uses the original rough-slot coprimality
indicator. It is not an additional missing supplier and no replacement
lemma was introduced. Its final `roughMuTrunc_norm_le` theorem also
explicitly calls `roughMoebiusSlot_norm_le`.

The `b075_terminal_cut` agent reported a bounded, comment-stripped source
reference scan over **22 actual baseline modules, 93–114 inclusive**,
against **202 omitted public declarations from 20 omitted or partially
represented parent modules**. The scan found exactly five missing APIs:

| Original owner | Actual APIs required by the bounded scan |
|---|---|
| `ImbalancedChen.Part3RoughAuxiliarySW` | `roughOneSlot`, `roughMoebiusSlot`, `roughOneSlot_norm_le`, `roughMoebiusSlot_norm_le` |
| `ImbalancedChen.Part3RoughSlotCharacterLift` | `roughOneSlot_eq_coprime_indicator` |

The scan reported direct `roughOneSlot_norm_le` uses in
`P3BActualHBBlockNorm`, the norm use in module 93, and indicator uses in
modules 93 and 94. It reported no references to `roughOneSlot_support`
or `roughMoebiusSlot_support`; neither support lemma was included.

The scan receipt is reported at P2's
`stage/remaining_93_114_missing_api_scan.json` and is to be included in the
root-managed compiler evidence package. This reviewer independently
verified the original supplier sources and the module-93 consumer; the
22-module scan is attributed to `b075_terminal_cut`, not represented as
an independently repeated scan. A bounded textual reference scan does
not replace elaboration or transitive kernel validation.

Root explicitly admitted this exact finite rough-slot/HB reuse scope:
add two original definitions and two original norm lemmas under their
existing owner, extend CharacterLift by its original indicator theorem,
and restore the original light import edges. No support lemma, SW
hypothesis, analytic framework, or mathematical proof replacement was
admitted or added.

### Exact original owner, retained blocks and import edges

New focused owner `ImbalancedChen.Part3RoughAuxiliarySW` imports
`Mathlib` and retains its original light edge to
`ImbalancedChen.Part3DistributionTargets`. Its original Git blob is
`40f6c79970ff344ac1876bd0e0c2099843827a92`; independent base64 decoding and
Git-blob recomputation matched. Original full-source SHA256:
`5704f674bf06b66f00ca737399bad61e0a2d6bc29e90af4392c589dd49654285`.

It copies the original namespace/context at lines 30–36 and exactly two
original declaration blocks:

| Original block | Retained declarations | SHA256 |
|---|---|---|
| Lines 236–248 | `roughOneSlot`, `roughMoebiusSlot`, `roughOneSlot_norm_le` | `a35e9b353c4dee97263c03037f7550f3e79e049a1bbda38c2fbc73dde11cf978` |
| Lines 254–262 | `roughMoebiusSlot_norm_le` | `d67128febd243c13c4c2e00dbd27b86071205145f07b076831dce4d8a1607e34` |

Their fully qualified names remain under `ImbalancedChen.Part3`.
The literal strict roughness predicate, Möbius sign, complex codomain,
and both unit norm bounds are unchanged. The second norm proof uses the
first norm bound and Mathlib's Möbius absolute-value bound; no SW theorem
is used in these retained proofs.

The existing focused `Part3RoughSlotCharacterLift` restores its original
edge to `Part3RoughAuxiliarySW`, retaining `Mathlib`. Its original source
blob remains `2451d36f89f3c3ce124b881bc36e4f1d755839cb`. The original
lines 19–61, including the exact indicator theorem at lines 58–60, are
now retained verbatim. Expanded retained-block SHA256:
`1494eadb511b377ceb9a3b7eb8095caeb503db5b23ac675a826e6e99f8f454ec`.
The previous seven declarations are unchanged; the only source edits
to that focused file are the restored import and the appended original
indicator declaration.

The original heavy parent sources and all actual consumers remain
unchanged. Original parent ownership and the import chain are preserved:
CharacterLift imports the focused AuxiliarySW owner, which imports the
existing complete DistributionTargets overlay. The latter continues to
import the focused Pan growth helper as already recorded above.

### Supersession, final inventory and exact accounting

The former CharacterLift overlay with SHA256
`fa8a30720f11862613c98f3fffe095e6e31261166029152c7f4e9193aecbe4d6`
is **superseded**. Its exact bytes are retained only at
`b4_phase1/overlays/historical/Part3RoughSlotCharacterLift.fa8a30720f11862613c98f3fffe095e6e31261166029152c7f4e9193aecbe4d6.lean`.
It is excluded from the final source set. The new immutable
`rough_slots_overlay_binding.json` explicitly supersedes the older
CharacterLift item for final-source acceptance; earlier binding snapshots
remain historical records rather than being rewritten.

The following five files are the **final source set** under
`/workspace/scratch/fce635802a52/b4_phase1/overlays/`.
Their hashes were independently rechecked when this final addendum was
written, and the two changed/new rough-slot sources match the new binding.

| Final source | Retained existing definitions | Retained existing lemmas | Final SHA256 |
|---|---:|---:|---|
| `Part3RoughAuxiliarySWChartBudget.lean` | 1 | 0 | `982f88679ef349ea0adc2bad84451214701f5563a2173daa282ce0734420e075` |
| `Part3RoughSlotCharacterLift.lean` | 2 | 6 | `e18bcb35d3c4693be8607a25676079dfe8db6968d81fac6e78f2deebde854a18` |
| `PanProductGridRanges.lean` | 0 | 1 | `b8f42acab403f685067a387cab861ec56d9b2d4ca01104d3836afbbf9b521e0d` |
| `Part3RoughAuxiliarySW.lean` | 2 | 2 | `c0d564fee2d8b89341bf1f0ccc6a2baa88f807158b91f9e372691b5a37f26f71` |
| `Part3DistributionTargets.lean` | Complete existing declaration file; not a subset | Existing declarations unchanged; one import added | `5f7b435147ad272aed0f48ef604f413e415830572f0fb18a53a33dde62f6aa78` |

Final accounting: **four declaration subsets, five existing definitions,
nine existing lemmas, fourteen retained public declarations**. The
complete DistributionTargets overlay is additional to those four subsets.
All retained definition, theorem-type and proof bodies remain original.
**New mathematics: 0. New F roots: 0.**

The new immutable binding snapshot is
`b4_phase1/overlays/rough_slots_overlay_binding.json`, SHA256
`6e6e0efb66b19f401139dff4cd1bf49fecec123b1c697e375c93e1b137cd2a18`.
Current uniform source-review status is **SOURCE_REVIEWED / UNCOMPILED**.
No compiler success, target-type acceptance, axiom acceptance or replay
success is asserted by this document. Those checks belong to the
root-managed compiler package for these exact final hashes. The full
SW, Pan-grid and character/L-series parent modules and omitted results
remain outside the focused-subset acceptance boundary.

This final documentation update changes no Lean source or binding
manifest. Source and manifest hashes were compared before and after the
update and remained identical.
