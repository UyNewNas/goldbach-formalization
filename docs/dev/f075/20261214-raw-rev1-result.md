# F075 V4 — raw.rev1 source-side reindexing

Date: 2026-12-14

Branch: `codex/f075-v4-each-20261214`

## Scope

This round implements the positive odd-source residual part of V4 `F075.raw.rev1`. It does not claim full F075 closure, a finite-`N` prime-progression estimate, or completion of `F075.raw.rev2`.

## Lean source

- `ImbalancedChen/F075V4RawRev1.lean`
- `ImbalancedChen/F075V4RawCommonHistory.lean` imports the rev1 module and exposes its actual-source compact-uniform certificate to the raw.rev2 candidate.

## Exact first-cube identity

For `1 < s ≤ 3`, each nonempty odd continuation layer `k > 0` satisfies

`s * suzukiLayer 1 2 (2*k+1) s = 3 * suzukiLayer 1 2 (2*k+1) 3.`

The empty continuation `k = 0` is retained explicitly and contributes `3-s`. Consequently, for every finite odd source layer `m`,

`s * finiteSourceLayer 1 2 (2*m+1) s = 3 * finiteSourceLayer 1 2 (2*m+1) 3 + (3-s).`

The correction is strictly positive for `s < 3`. No even-source lower residual is subtracted; the argument is confined to the positive odd-source direction.

The corresponding genuine source factor is proved from the existing Section-13 source contract:

`1 + suzukiProposition118SourceTPlus s = 2 * exp(γ) / s = (3/s) * (1 + suzukiProposition118SourceTPlus 3).`

## Compact-uniform limit for s ≥ 3

For each fixed compact interval `[3,S]`, the odd-source partial sums are:
1. continuous (finite sums of the actual continuous Suzuki layers);
2. monotone increasing (each odd layer is nonnegative);
3. pointwise convergent to the genuine odd source series;
4. continuous in the limit, using the JR identity `T⁺(s)=F(s)-1` on `s≥3`.

Dini's theorem therefore gives uniform convergence on each fixed compact interval. This is a fixed-truncation-before-uniform-limit argument; it does not infer uniformity down to `s=1` from pointwise convergence.

## Boundary of this result

- The source-side first-cube reindexing and compact-uniform source-series limit are now explicit Lean declarations.
- The actual finite-`N` Rosser prime-sum / physical coefficient error bridge still must be bound to this source result.
- The common raw history candidate retains the ordinary-root reserve, six-integral approximation, and normalized six-gain limit on the same original coarse tables and restoration buffer.
- The logarithmic small-last-coordinate integral bridge, ideal-domain consistency, and the full V4 raw.rev2 consumer remain open.
- No locked formula is marked ACCEPTED by this source commit.

## Validation

Static source scan found no `sorry`, `admit`, `native_decide`, `unsafe`, or new `axiom` declarations.

Strict Lean compilation, independent kernel replay, and `#print axioms` output are still pending. The available compile queue has not started the submitted inspection task; therefore this source is a candidate, not an accepted build.
