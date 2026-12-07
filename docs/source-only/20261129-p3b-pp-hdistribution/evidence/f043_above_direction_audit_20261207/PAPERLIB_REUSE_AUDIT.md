# PaperLib bounded reuse audit — 2026-12-07

**Status: SOURCE_TYPE_REVIEW_REJECTED.** This was a source-type review for the current F043 `modeHighRemainderAbove` obligation, preserving the actual rough alpha, tau^11-bounded beta, moving residue N, original signed Full87 rho/keep/tag, and the existing eight-field ClassicalInputs boundary.

The upstream was pinned once to [`91adefe6461210c45db016e24d90cbff62062886`](https://github.com/google-deepmind/formal-papers/commit/91adefe6461210c45db016e24d90cbff62062886). Only `PaperLib/NumberTheory/Sieve` and `PaperLib/NumberTheory/ShortIntervalDispersion` were listed, and two candidate files were reviewed. This is not a whole-repository audit.

| Candidate | Blob | Rejection |
|---|---|---|
| [CompositeConductorBV.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/NumberTheory/Sieve/CompositeConductorBV.lean) | `c63f859f93d28a6ef4bac709ca61da1e0d946d25` | `Chebyshev.exists_sum_Icc_maxPsiModError_le` requires Q <= sqrt(x)/log^B(x). Its general double-L2 supplier retains Q*sqrt(x), and the psi-error theorem does not supply the actual rough convolution or signed Full87 modulus sum. |
| [BilinearBound.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/NumberTheory/ShortIntervalDispersion/BilinearBound.lean) | `f44b1c5a8d88dad83fd0a612950f9e6cc2193408` | `CircleMethod.exists_dyadicBilinearExpSumMeanSquare_le_of_lt` estimates a short-interval integral mean square with rational-phase assumptions and a d_5 coefficient bound. It does not give the moving-residue signed physical-modulus estimate; tau^11 does not imply d_5. |

The primary declaration types and relevant exact excerpts are recorded in `PAPERLIB_REUSE_AUDIT.json`. Both reviewed primary proof bodies were inspected. A file-local scan found no occurrences of `axiom`, `megatheorem`, `sorry`, `admit`, `native_decide`, or `unsafe`; this is not a transitive axiom audit. **Transitive axioms, licenses, upstream/target toolchain compatibility, compilation and kernel replay were not reviewed or performed.** No port, import, adapter or external assumption was added.

The bounded search found no directly applicable supplier for the unchanged sameAbove obligation on the unchanged complete physical carrier (the obstruction already occurs below Theta = 0.598, before the original small-attachment reserves; the current consumer allows the N^(3/5) cap). The missing arbitrary-logarithmic-saving bound remains **OPEN**. New accepted suppliers: **0**; new finite coverage: **0**; newly closed formulas: **0**. Search stopped at the authorized bound; no claim is made about unreviewed upstream files.
