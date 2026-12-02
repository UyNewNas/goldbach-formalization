# F041: physical norm insertion and normalized actual diagonal

Base: `23800bf22d03a81dfb503d46cc559914186ed4bc` on
`codex/line-b-m001-actual-s1-20261201`.

Frozen source: `UyNewNas/chen-imbalanced-semiprimes`,
`b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/analytic-appendix.tex`
(blob `7cf3bbb16cd8924565eb439e474e0674f04631da`).
The exact tags are `ana:scale-substitution`, `ana:norm-insertion`,
`ana:W4-expansion`, and the diagonal normalization after
`ana:ratio-table`.

## Established local conclusions

Let x=UV, Q=Q1, H=actualSquareE2Cutoff a j k,
H0=Q1*R^2*S^2/V, D0=U^2*R^2*S/x, and F=2^p.2.2.

1. The original dyadic index bank, medium geometry and occupied W4 image
   imply the polynomial caps required by the existing arithmetic budgets.
   The cutoff is positive and at most x^23; a fixed exponent 32 covers
   S, H, F and 2*S*floor(H). No free polynomial-cap assumption remains in
   the physical budget consumers. When H<1 the literal beta L2 is zero.
2. `f041ScaleBlock_of_selectedModuli` constructs a scale witness from
   the canonical factors of an original selected modulus pair.
   The *same* rough pair lies in the original product block and in the
   R/S factor blocks. Hence 2^k <= 4RS and 2^j <= y^2.
   The actual cutoff satisfies H <= 320*y^2*log(x)^5*H0.
   One threshold, chosen before all moving atom and block labels, yields
   H <= x^epsilon*H0 and H/S <= x^epsilon*(Q1/U)*D0.
3. Original medium admissibility gives D0 <= 8*x^(-8*sigma) and
   Q1/U <= x^(-sigma). Choosing the selectable cutoff exponent sigma
   proves H/S < 1 uniformly eventually.
4. `f041ActualBeta_normInsertion` consumes the actual beta budget and
   the proved ratio, obtaining betaL2 <= K*x^epsilon*(H*S)^2*F/nu
   for every nu>0. The nu=1 instance is the total nonzero coefficient norm.
   Constants and thresholds precede all moving data.
5. `f041ActualW4Diagonal_normalized` consumes the actual diagonal,
   occupied B,C,F caps and physical cutoff:
   prefactorSq * norm(actualDiagonal) <=
   K*x^epsilon*(U^2/Q1)^2*D0.
   The endpoint constants are exactly 4*4*8=128. Two epsilon/2 costs
   combine to the one final epsilon.
6. The old scalar normalization candidate has been verified in the pinned
   environment. Its six original proof bodies are reused unchanged, and
   `D2_eq_frozen` identifies the factored D2 with the frozen real-power
   expression. This algebra supplies no spectral estimate.

## Scope boundary

`f041ScaleBlock` records the needed geometric consequences of an
original occupied tuple. It is proved for original selected moduli; it
does not reconstruct all individual product gates of both independently
expanded Lambda factors. After upper-cutoff subtraction and polarization,
a separate global assembly must establish the needed common R,S relation
for every actual coupled row. Merely having two independently nonempty
rough supports does not establish 2^k << RS.

The off-diagonal spectral return on the actual beta remains open.
F041, F043 and hUpper remain OPEN. **New closed locked F formulas: 0.**
The results above close local obligations under their displayed actual
support conditions; they are not a proof of the full medium target.

## Verification

Pinned Lean 4.33.0-rc1, Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
All four added modules compile. Eighteen printed target audits contain
only `propext`, `Classical.choice` (printed `choice` in M001) and
`Quot.sound`; the final source screen has no prohibited token.

Each module also passed:

```sh
/workspace/toolchains/lean-4.33.0-rc1-linux/bin/leanchecker --verbose ImbalancedChen.MODULE
```

This replays every new constant in the named module relative to the
imported environment. No fresh replay of all imports and no complete
clean Lake build is claimed.

The actual isolated workdir, exact source/object hashes, command roles,
task statuses and timings are in `verification.json`; final tool output
is retained in the adjacent `*.log` files. Sources were compiled with
`lean -o lib/ImbalancedChen/MODULE.olean ImbalancedChen/MODULE.lean`
against the pinned existing import overlay.

Independent read-only review checked the original modulus binding,
constant 320, H/S exponent, quantifier order, constants 4/4/8, two epsilon
payments and scope boundary; it found no blocking/high issue.
