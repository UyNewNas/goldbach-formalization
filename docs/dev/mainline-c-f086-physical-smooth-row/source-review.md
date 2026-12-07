# F086 physical smooth-row source review

Date: 2026-12-07. Baseline: line C commit `7e2ef9f6cfde077259c313084eb509c109c83a47`.

**Result: PASS for the requested static scope.** Three restored source modules preserve their definition bodies and declaration statements. The new module adds exactly the two intended physical-row identities. This review used local source and receipt files only; it did not run Lean, a remote task, or an external search. Compilation, kernel replay, import resolution, and axiom evidence belong to the separate build receipts.

## Restored modules

Full diffs were inspected. After removing comments and normalizing whitespace, all 46 declaration headers agree with the baseline, including the three private theorem headers. All 16 `def`/`abbrev` bodies agree. The remaining 30 declarations are theorems. Imports, namespace placement, and mathematical parameters are unchanged.

| Module | Definitions / abbreviations | Theorems | Changes |
| --- | ---: | ---: | --- |
| `P5ZU1011CompactLogIntervalSmoothing` | 5 | 13 | Open the `ContDiff` scope; replace the final derivative-budget tactic sequencing with the compatible sequential form; update the build-status comment. |
| `P5ZU1011FourDimensionalSmoothBoxAtoms` | 6 | 11 | Open the `ContDiff` scope; use `push Not`; normalize the existing mixed-derivative product proof with `simp`; update the build-status comment. |
| `P5OriginalPresievedOuterAtomCoefficient` | 5 | 6, including 3 private | Give the existing descending-list hypotheses explicit `Pairwise (· > ·)` types before `eq_of_pairwise'`; update the build-status comment. |

The statement-preservation check is a source-level comparison. The older files were drafts, so this review does not claim a comparison between two previously elaborated environments. The added notation scope and changed tactics make the unchanged mathematical statements usable by the pinned compiler.

Canonical baseline Git blobs are respectively `9997cfac8d5a346fdeeab87a23c852f11fc18db4`, `475ec8a05d41708f0e01a6c9718f2a1116e41e74`, and `b7474ca9069ff73df670359b168dccf887dad3c9`. The local archival copy of the first module contains one additional final newline; removing exactly that one byte reproduces its canonical Git blob and source SHA256 `91654dd5be77ebdd6138d1e1542910266d980a74655fcf1d2dce66d1c684f7fd`. That retrieval artifact has no declaration-level effect; no archived source was altered by this review.

## Two new theorem statements

`actual_outerSigma_eq_rank_beta_smooth` applies to the original supported physical modulus `(∏ i, t i) * (e * d)`. It retains the actual prime-box tuple, the actual small Rosser support, and `fixedRoughSupport (ordinaryRetainOdd L)`. It expands the existing frozen coefficient into the rough sign `(-1)^d.primeFactors.card`, the corresponding common beta plus/minus value, and the product of all four original one-dimensional smooth weights at the actual prime logarithms.

Its proof composes the existing `outerSigma_eq_mark`, `presieved_coefficient_value`, `roughWeight_eq_slot_sign`, `canonicalSlots_length`, and `native_boxAtom_separated`. The common level is still `N^(nu*epsilon)`, independent of the rough divisor. `delta`, `fine`, and `cell` remain the original smooth-row arguments. Rank zero and zero beta values remain included.

`actual_outerSigma_eq_rank_beta_smooth_fibres` states the same identity at every modulus `q`, with the exact filter `(∏ i, t i) * (e * d) = q`. It reindexes the existing finite modulus support through `sum_smallRoughModuli`; the necessary small/rough prime-support facts are supplied by the existing support lemmas. Thus the triple sum has the original carrier and no extra multiplicity factor or assumed coverage statement.

The ordinary rough selector is unchanged. Its squarefreeness and original upper-prefix gates remain attached to the same `fixedRoughSupport`; the support is not replaced by an unrestricted collection of squarefree divisors. The existing `actualSmallRoughModuli_squarefree` and canonical-slot facts supply the corresponding arithmetic interpretation.

### Hypothesis accounting

Both statements retain the selected-row membership, `1 < N`, positive `nu` and `epsilon`, the original epsilon budget, prime-box separation, and the original cutoff condition. They explicitly use `heta : 0 < eta` to derive `1 < L` from the existing `rational_parameters` supplier and the row certificate. This is the original positive parameter domain. Relative to `outerSigma_eq_mark` alone, `heta` is an additional explicit argument needed for the sign-sensitive coefficient evaluation; it is not a new analytic supplier or an assumption of the desired coefficient identity.

No premise assumes a coefficient identity, a nonzero beta value, positive rough rank, prime-product distribution, a density estimate, or an identification of unweighted gamma coefficients with smooth weights. The new module contains exactly two `theorem` declarations, no new definitions or axioms, and no `sorry`, `admit`, `opaque`, or `unsafe` tokens outside comments. The result remains the physical-row input to the fixed W-atom expansion; no weighted W convolution or later analytic obligation is claimed here.

## Reviewed file identities

These SHA256 values bind this review to the actual local candidate bytes:

| File under `src/ImbalancedChen/` | SHA256 |
| --- | --- |
| `P5ZU1011CompactLogIntervalSmoothing.lean` | `b0bd9c3853130d7004c60cf211960b337a8911406d7ee91f1604f16aef0460d5` |
| `P5ZU1011FourDimensionalSmoothBoxAtoms.lean` | `930726c178eff531b81c05959b27830cac5ecb8a3b4cc72296986b4df1da3080` |
| `P5OriginalPresievedOuterAtomCoefficient.lean` | `4dc3e78b09ab4395d77afb397626c98d5201fa8a3a7f9d67efe4f3e2862767d6` |
| `P5OriginalPresievedOuterSmoothRow.lean` | `2bdeda8340f6c10bf5934aa32e2aebb4bf2cdba913827e6815bd69be45e91ff2` |
