# B7 · F041 actual Poisson modes on the unchanged W4 coefficient

Base B commit `c95a1460b5bdb315e6bbdeb1ea500576ccb40892`, branch
`codex/line-b-m001-actual-s1-20261201`. The active endpoint is Phase I at
`b = 3/4`. The original F041 is shared by both stages and its statement
is left intact.

## Manuscript deduction

The frozen source is
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/analytic-appendix.tex`, blob
`7cf3bbb16cd8924565eb439e474e0674f04631da`. The consumer is its derivation
of `ana:spectral-polynomial` and `ana:returned-polynomial` from
`ana:off-diagonal-kernel`. The zero term is the $D^2YZB^2$ term of that
returned polynomial, up to a subpower factor.

- `P3BM001ActualSquareE2W4PoissonZero` proves that the actual beta vanishes
  on levels noncoprime to the original residue. The two rough labels in
  each summand give the product coprimality; the coefficient is still the
  sum over the original labels. The same module splits off exactly the
  frequency zero and applies the Ramanujan gcd bound on the literal
  smoothing bank $C/2\le c\le 5C/2$. On a single signed Y,Z block,
  injectivity of the absolute first coordinate and Cauchy give
  `f041ActualBeta_zeroPoisson_sq_le_subpower`. Its size premise is
  $2|a|Y\le x^\kappa$ with $x=a.\mathrm{scale}$. The constant is
  uniform in the actual atom and coefficient.
- `P3BM001ActualSquareE2W4PoissonTail` cuts the signed integer frequency
  series at the common $J=\lfloor(C/D)X\rfloor$. The literal
  $c,z$ coprimality gate and sign of the linear frequency stay in the
  kernel. The first omitted frequency gives
  $|(D/c)m|\ge 2X/5$. The already proved Schwartz decay and lattice
  summability give the uniform per-key tail
  $K_k\sum_c c/(1+2X/5)^k$ for $X\ge0$.
- `P3BM001ActualSquareE2W4PoissonDecomposition` composes these on one
  W4 block. The exact sum has its original determinant diagonal,
  the Poisson zero term, the retained signed nonzero frequencies
  and the discarded series. The retained interval removes zero
  exactly once. The off-diagonal sum restricts to levels coprime
  to the residue using the actual beta's vanishing theorem.

The cost comparison favors the existing physical Poisson identity,
signed dyadic beta carrier, Ramanujan estimate and uniform divisor
subpower bound. The new work is their application to the exact W4
coefficient and common frequency split. F049 and the densityConstant
interface continue to use their prior receipts.

## Terminal delta

F041 remains OPEN. This removes the exact zero/retained/tail split,
the original level gate, the zero-mode bound at its explicit
polynomial-size premise, and the pointwise Fourier tail cut.
The occupied-scale premises and the final tail payment across W4
still need their assembly. The normalized amplitude separation,
cusp/packet transport, regular and exceptional spectrum, and signed
medium return require their actual manuscript inputs. No new numerical
IDs, frozen F closures or S1 variant closures.

## Verification boundary

The new modules were checked in the ordered Lean 4.33.0-rc1 import
environment used by B6 with Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`. The compiler receipts record
the source, object and logs. The declaration graphs label type edges and
proof-value edges separately. Independent `leanchecker` replay covers
each new module. Imported suppliers continue to use their prior receipts.
