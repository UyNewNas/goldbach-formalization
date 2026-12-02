# F041 actual independent Lambda factors and endpoint separation

Base commit: `95070354164fbe8fd16e088f65259f51139aab92`.
Branch: `codex/line-b-m001-actual-s1-20261201`.
Frozen source: `UyNewNas/chen-imbalanced-semiprimes@a988cba584d803ae2856a0de50efb582f4f3dd6a:paper/release-20261106/en/analytic-appendix.tex`, ana:E3-bare-reduction and preconditions of ana:W2-definition (lines 423–530).
Lock: `short/docs/FORMULA_LOCK_1106.md`, F038–F041.

## Accepted finite steps, not closure of F041

* `actualSquareE3_prefix_eq_independentLambdaFactors` directly consumes `actualSquareE3_prefix_eq_signedSpacing` and `literalLambda_sum_reindex`. The two smooth factorizations of d are independent; the two rough products remain subject to their own original prefix interval. The original complex factors, signed h and f, exact recovered q, original denominator and all clean gates survive.
* `actualSquareE3_prefix_eq_fourUpperCutoffs` directly consumes that actual-prefix equality. It uses natural lower endpoints l>0, A=l-1, and upper endpoints B. It replaces both closed product intervals by the exact signed four-corner combination. The physical coefficients are the original gamma2(u*s) and gamma3(v*t), masked only by their respective physical carrier membership after fixing the smooth factors. The private norm bounds use the original MediumAdmissible unit bounds.
* `actualE3_cleanGate_factor_s1` exactly splits the original clean gate for w1=r1*s1 and w2=r2*s2 into cleanGate for w1=r1 and w2=r2*s2 and Coprime s1 (|a|*n1*r2*s2). This is the s1-dependent condition needed by the manuscript's W2 construction. No cross-coprime class is asserted to have been constructed here.

## Verification

Lean 4.33.0-rc1 (62eed1db4d67327ec8120be05f1a1b0847d74561), Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. The previous P1 isolated workspace and explicit LEAN_PATH were reused. The previous 57 project dependency source and object hashes matched their accepted receipt exactly. The new module passed strict Lean compilation (-j2 -M16000 -DwarningAsError=true), all three public declarations' transitive axiom checks (only propext, Classical.choice, Quot.sound), independent target module leanchecker replay with exit 0, and a strict Lake environment source check. The comment-stripped target forbidden-token screen passed.
Final source SHA256: e5c09c6460036849110cbb5e1f99649f4f7244bcac25bd3df6a3153d79a4a5e2
Final object SHA256: 6b2fccb4a301c6baa3c8bb20cc8a450e7ffb8c672a1b97054ff9abe7d3e84aff
Final source Git blob: 800a6034e1067391191fff86b31b847af7613208

The shared external goldbach checkout emits a local-change warning. No full rebuild or independent replay of external dependencies or of the full repository is claimed. The earlier exact signed-spacing verification is referenced by the base commit. The task history includes failed attempts (strict lint and endpoint case arithmetic), successful final target compilation, axiom/Lake checks, and the separate direct kernel replay with pipefail.

## Remaining locked obligation

F041 remains OPEN; new fully closed F formulas = 0. The exact bare-prefix spectral saving still needs the bounded number of cross-coprime classes, actual polarization/rough dyadic block selection, Fourier product-upper-cutoff separation with a common logarithmic L1 majorant, the actual W2/W3/W4 positive-square chain, uniform spectral bound and block summation. The finite results do not prove ana:E3-bare-reduction's asymptotic bound, F041, F043, F050 or hUpper. No new external mathematical theorem has been admitted. Do not register the entire F041 as closed.
