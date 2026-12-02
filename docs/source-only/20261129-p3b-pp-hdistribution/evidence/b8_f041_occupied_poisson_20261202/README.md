# F041 on occupied W4 blocks

Base `92997ee6ae078459464c237ec37b3d69c6822f0c` on
`codex/line-b-m001-actual-s1-20261201`. Phase I uses `b = 3/4`.
The frozen reference is
[`analytic-appendix.tex`](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L677-L741)
(blob `7cf3bbb16cd8924565eb439e474e0674f04631da`).
The deductions concern the actual W4 off-diagonal contribution leading
to `ana:spectral-polynomial` and `ana:returned-polynomial`.

## Manuscript deductions checked

- `f041ActualBeta_zeroPoisson_sq_le_physical` applies the returned
  zero-mode square bound `K x^epsilon D^2 Y Z B^2` at the original
  retained height. If the signed dyadic support has a nonzero beta,
  one term in its active fibre certifies a key with
  `Y <= |u| < 8 F H S`. The established physical caps for `F,H,S`,
  together with the original residue size, imply
  `2 |a| Y <= x^(kappa+101)`. If the beta vanishes on the block,
  the zero contribution is zero. The subpower constant is chosen
  before all moving atoms and labels.
- `f041ActualBeta_poissonTail_sq_le_occupied` pays the omission at
  `J=floor((C/D) x^eta)` on the actual occupied W4 blocks.
  The original rough supports and occupied-block map give
  `C <= 32 x^3`. The fixed Schwartz derivative order can then be
  chosen given only `eta,L`. Cauchy on the original signed beta
  carrier yields the squared error `K x^(-L) Y Z B^2` for every
  `L>0`, with the same aggregated complex beta and the same coprimality
  gate. The dyadic lengths and aggregate square mass remain explicit.
- `f041BetaKernelCommonNonzeroPoisson_eq_sum_signed_dyadic`
  partitions the B7 finite nonzero sum into common magnitude
  intervals `[2^j,min(2^(j+1),J+1))`, evaluating the original
  Poisson summand separately at each of `+n` and `-n`.
  It retains the original modulus bank, level gate, and complex
  Fourier factor. `f041_occupied_commonPoissonBlock_scale` gives
  `P>0` and `PD/C <= X` on every nonempty interval, with `P=2^j`
  and the original common cutoff allowance `X`.

## Verification scope

All three modules compiled in the ordered Lean 4.33.0-rc1 environment
with Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and each
was replayed independently by `leanchecker`. The four theorem axiom
reports contain exactly `propext`, `Classical.choice`, and
`Quot.sound`. The combined graph recursively records 214 project
declarations in 33 modules, with separate type and proof-value edges.
The compiler receipts bind the new source, object and execution logs.
Imported suppliers are covered by their existing receipts. The build
scope is the three new modules in this pinned import environment.

F041 remains **OPEN** at the actual normalized amplitude separation,
cusp and packet spectral transport, the regular and exceptional
estimates, and the signed medium return. Existing F049 closure is
reused. This checkpoint adds zero frozen formulas, S1 variants, or
unique numerical certificate IDs.
