# F041 actual full-modulus cusp-one geometric input

Base `6ffab125f8aa9a60a9b9b9693c3ec61a8544fc2a` on
`codex/line-b-m001-actual-s1-20261201`. The frozen input is the
[cusp conversion in the analytic appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L943-L970).
The actual W4 kernel reaches the geometric side of the signed
Kuznetsov identity at trivial character, level `z` and the original
infinity and cusp-one scaling.

- The original coprime residues biject to the literal double cosets.
  The normalized positive lower-left entry is `c sqrt(z)`.
  `physical_kloosterman_eq_cuspOne` verifies the returned phase and
  the original complete sum in that chart.
- `f041SignedPoissonKloosterman_eq_positive_cuspOne` uses negation on
  the actual residue group to replace the negative first index by
  its positive magnitude. The second index `h` is simultaneously
  negated, including when the original signed beta key is negative.
  The original Fourier transform parameter retains its sign.
- `f041ActualBeta_signedPoissonBlock_hasSum_fullCusp` inserts the
  exact geometric row into the full W4 Fourier expansion.
  The common frequency interval and mode are unchanged.
  The inverse cusp phase `e(-h/z)` multiplies the original beta
  and its Fourier phase, independently of modulus and first
  frequency. At each level the trace normalization is
  `1/(c sqrt(z))`, the argument uses the exact `|h|`, and
  the row ranges over all positive coprime moduli.

The archived arithmetic sources are recorded in the compiler source
bindings. The literal packet integral uses the exact archived bytes.
The cusp support files use targeted Lean 4.33 matrix, cast, and
scope adaptations. The oriented bottom-row, zero-coset, and nonzero
cusp modules retain the declarations needed at this input. Independent
replays cover both new W4 consumers and their compiled arithmetic
suppliers. The validation uses the ordered Lean 4.33.0-rc1 and pinned
Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` import environment.

The next open input is the actual signed spectral identity on this
geometric sum. It requires the normalized Maass, Eisenstein and
positive-sign holomorphic spectrum in the same scaling. The ABL
packet transform, regular and exceptional estimates, and medium
return remain open. This checkpoint adds zero frozen formulas,
S1 variants or numerical certificate IDs.
