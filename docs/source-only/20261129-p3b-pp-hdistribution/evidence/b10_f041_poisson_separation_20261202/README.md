# F041 exact separation of the actual signed W4 Poisson sum

Base `c4a0c2029975387589e11e8edc1d2c7bfeb5ebcc`, branch
`codex/line-b-m001-actual-s1-20261201`. The source is the
[finite-interval Fourier separation in the frozen manuscript](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L703-L741).
The outputs supply the separated nonzero amplitude and its Fourier
coefficient loss before `ana:packet-coefficient` and
`ana:spectral-polynomial`.

- `f041ActualBeta_signedPoissonBlock_hasSum` proves the exact
  reconstruction of the original finite W4 sum by Fourier modes. The
  common positive magnitudes lie on the same clipped dyadic interval
  at every level. Each original Poisson frequency is the designated
  signed value of that magnitude, and the complete Kloosterman sum,
  inverse level, finite modulus set and coprimality gate are retained.
  The mode phase `e(l1 n/(64 P))` depends only on the common magnitude,
  and the actual beta is multiplied by `e(l2 |u|/(64 Y)+l3 z/(64 Z))`
  on its original carrier. The complex coefficient
  `actualCoeff (PD/C) sigma l` and spectral mode use the same amplitude
  attached in B9. The result uses the exact scalar
  `D sqrt(Z)/(c sqrt(z))`.
- `f041_occupied_signedPoisson_fourier_cost` consumes the B8 bound
  `PD/C <= X` for each occupied block. For any fixed derivative
  order `J0`, choose the shared allowance
  `X = x^(epsilon/(8*(J0+3)+2))`; the square of the actual weighted
  Fourier norm is at most `x^epsilon` above a uniform threshold.
  The five reused modules supply absolute weighted summability
  and the common period-64 Fourier reconstruction on the exact
  normalized amplitude, including both signs.

The five supplier sources were reused byte for byte from
`4b9d2e95b777634723f400450ac4fdd4e7c37509`. Their archived source-only
headers are retained. The new consumer and its scale application
are proved in `P3BM001ActualSquareE2W4PoissonSeparation`. Source
and imported-object bindings, verification commands, hashes, axiom
reports and separate declaration-level type and proof-value edges
are in `compiler/`. Each of the six modules has a successful
Lean 4.33.0-rc1 compile and an independent kernel replay in the
pinned import environment, with Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.

F041 remains **OPEN**. Its next input is the manuscript cusp conversion
and coprime packet transport of this exact finite Fourier-mode sum.
In particular, the packet phase must match the chosen period 64
when feeding the B6 packet coefficient. The regular and exceptional
spectral estimates, restoration of the common physical scale and
the medium return are still open. This checkpoint adds zero frozen
formula closures, S1 variants and numerical certificate IDs.
