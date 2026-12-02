# Original regular Kloosterman operator on interval rows

The finite Kloosterman matrix is the actual complete sum from
OriginalSmoothPoissonTail. The two unnormalised DFTs and the
unit-inverse restriction give the exact squared energy and its
sharp q² bound, including at q = 1 and composite q. A nonzero
unit character attains the complete bound. The realness identity
uses literal conjugation and the negation permutation on the
same complete residue carrier.

The original folded-rectangle estimate unfolds the half-open
intervals before using that actual operator. Each residue
occupancy is the quotient or its successor, including for
lengths exceeding a full period. For both interval lengths at
most H, the resulting bilinear bound has exactly c + H times
the two row norms.

The occupancy proof is extracted from the archived common
interval Parseval source. The sign proof reuses the exact
arithmetic involution from the archived reciprocal Poisson source.
The interval folding proof retains the finite row Cauchy–Schwarz
argument while omitting unrelated historical cubic imports.

This is the arithmetic input for the original long-modulus Taylor
estimate and the all-parameter Gaussian row analysis. The short
modulus square-root phase estimate is a separate remaining input.

Each module was compiled with Lean 4.33.0-rc1 and Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 with warnings treated as errors.
The receipts bind source, build log and local object. The independent
declaration audit records type and proof-value edges separately.

| Scope | Axiom roots | Project declarations | Modules |
| --- | ---: | ---: | ---: |
| regular_arithmetic | 9 | 60 | 8 |

All audited roots use only propext, Classical.choice and Quot.sound.
F041 remains open at the actual spectral estimate.
