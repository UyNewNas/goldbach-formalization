# Residue subpower: provenance and quantifier audit

## Scope and accepted source

The accepted module is `ImbalancedChen/P3BM001ResidueSubpower.lean`, namespace
`ImbalancedChen.Part3.M001`, source SHA256
`f00e97ecc342967939b6fe75b0b6f9d024ef9310c0de2ba5b5e10af2bb0b0271`.
This note changes no Lean source and records no additional formula closure.

**The three private subpower helpers are reused proof extraction. They are not
three new manuscript closures and add no separate formula count.** The public
wrappers specialize that existing argument to ordinary divisor powers and to
the actual moving residue required by the exact-product first moment.

## Existing proof sources

The accepted project module `ImbalancedChen/Part3SharedFirstFactorHighConductor.lean`
already contains the three private proofs at lines 33–102. Its observed source
SHA256 is `84832e83486b1f786099ba9592bbe51aa934180f037c32f83397e386b0f68fc6`.
It imports `ChenLiuCoprimeProducerShort`, `ConductorChangeLevelLedger`,
`ImprimitiveConductorWeightLinear`, `LiLiuPrereqFouvryDivisorMean` (all under
`MathlibNt.AnalyticNumberTheory.LargeSieve`), and
`Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`. Only the last two imports
are mathematical prerequisites of this small extraction.

The original upstream repository is `subfish-zhou/goldbach-lean`, pinned at
`09b97db5764ade1246bfb77206baa1b124760958`. Full source hashes, declarations,
imports, and line excerpts were read in the pinned compiler environment; see
[the source probe](tau_source_probe/job_output.log).

| New private helper | Existing upstream declaration and source | Verified whole-file SHA256 |
| --- | --- | --- |
| `residueSubpower_fouvryTau_pow_pointwise` | `fouvryTau_pow_pointwise`, `MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryWeilBridge.lean`, lines 69–77 | `96022af91efc4467a5776267f068e08d6b8b462f0886e33568033993b649d87f` |
| `residueSubpower_eventually_fouvryTau_le_rpow` | `eventually_fouvryTau_le_rpow`, `MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryTauPointwise.lean`, lines 17–57 | `ab97eb2c5a7b4e1b2dc349ce1daff46eebcc0988a52aca1f3ddfc86df0899333` |
| `residueSubpower_fouvryTau_le_const_rpow` | `fouvryTau_le_const_rpow`, the same `LiLiuPrereqFouvryTauPointwise.lean`, lines 60–76 | `ab97eb2c5a7b4e1b2dc349ce1daff46eebcc0988a52aca1f3ddfc86df0899333` |

The source probe also verified identical copies under
`research/wu2008/src/MathlibNt/AnalyticNumberTheory/LargeSieve/`.
The extraction changes private names and formatting, while preserving the
proof argument: the full fixed-order moment bounds one summand, arbitrarily
high moments and logarithm asymptotics give an eventual subpower bound, and
one finite initial-segment constant covers all positive integers.

## Import boundary

The upstream `LiLiuPrereqFouvryTauPointwise` imports
`LiLiuPrereqFouvryWeilBridge`; that bridge imports
`LiLiuPrereqFouvryCompletion`, `LiLiuPrereqFouvryDivisorMean`,
`Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics`, and
`Mathlib.Data.ZMod.Coprime`. Directly importing it would require the unrelated,
unverified completion/Weil bridge chain in this accepted environment.

The project's earlier public provider,
`ImbalancedChen/Part3PolynomialResidueDivisorBound.lean`, has observed source
SHA256 `7cbc4c842aa4dbf18ab9644465e4983014c8aaf8bd38f74dd1b37a5574a2feda`
and imports `ImbalancedChen.Part3CleanBetaLargeGCDMajorant` plus power
asymptotics. It would bring the unverified dispersion chain into this leaf.
The [active import-path probe](tau_import_probe/job_output.log) found no objects
for either upstream module or that public project provider. It found the
accepted `LiLiuPrereqFouvryDivisorMean` object, SHA256
`089ff1853312afebd72d907ad16744170329a958a3f23b819459cb470d087531`.

The new module imports exactly:

```lean
import ImbalancedChen.Part3DistributionTargets
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
```

`Part3DistributionTargets` supplies the actual atom and admissibility
definitions. The proof uses no Weil, distribution, or freely assumed divisor
estimate.

## Quantifier audit

`divisor_pow_subpower` has the order

```text
∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (n.divisors.card : ℝ)^r ≤ C * (n : ℝ)^epsilon.
```

Thus `C` depends only on the fixed exponent `r` and positive `epsilon` and is
chosen before `n`. The wrapper uses the existing `fouvryTau_pow_le 2 r` and
`fouvryTau_two` to compare the ordinary divisor power to `fouvryTau (2^r)`.

`residue_divisor_pow_subpower` has the order

```text
∀ B : ℕ, ∀ kappa epsilon : ℝ, 0 < epsilon →
  ∃ C : ℝ, 0 < C ∧ ∀ sigma c0 : ℝ, ∀ a : MediumAtom,
    0 < c0 → MediumAdmissible B sigma kappa c0 a →
      (a.residue.natAbs.divisors.card : ℝ)^(B+1) ≤ C * a.scale^epsilon.
```

Consequently `C` depends only on `B`, `kappa`, and `epsilon`; it precedes
`sigma`, `c0`, and every field of the varying atom. There is no atom-dependent
constant and no sign assumption on `kappa`. With `K = max 1 (1+kappa)` and
`eta = epsilon/K`, admissibility gives `1 ≤ a.scale` and
`|a.residue| ≤ a.scale^K`. The positive lower residue range gives
`a.residue ≠ 0`, ensuring the divisor argument is positive. Applying the
ordinary bound at `eta` then gives the displayed exponent `epsilon`.

## Accepted verification

The [accepted receipt](residue_r2/receipt.json) records
`COMPILED_DEPENDENCY_AUDITED_REPLAYED` against accepted branch head
`79cc679b7a85c817714dabb58c7280d1a5089163`, Lean `4.33.0-rc1`, Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and the pinned Goldbach revision
above. Direct compilation, axiom audit, target `leanchecker` replay, and
normal `lake env lean` all exited 0; compile/Lake logs contain no warnings.
Replay scope is the target module over pinned imports, **without `--fresh`**.
The [axiom audit](residue_r2/axioms-ImbalancedChen.P3BM001ResidueSubpower.log)
lists only `propext`, `Classical.choice`, and `Quot.sound` for all three public
declarations. The receipt reports no forbidden source tokens.

Object SHA256:
`4aa2e3dec02af10ddb317a9e3ec39e03ab217ae6cb28ee5ddf90dfe3e4b5ab24`.
Receipt SHA256:
`cdf410ecf5c74ea4e0a77d5023d513fecf528b782e783ef69a795ff3eb0a4c21`.
