# Original normalized parabolic scattering constant

The original positive denominator is grouped modulo c times the
observing cusp width. The coefficient uses the actual framed-row
predicate and the same scaled lattice power kernel already proved
for the signed character rows. The phase and the two widths retain
their original positions.

The full cusp function is the exact incoming term plus the sum
over positive denominators. The two oriented signs cancel the
original one-half only in the outgoing branch.

Absolute convergence on the unit horocycle justifies integrating
the original outgoing rows one at a time. The zero Fourier mode
is the same Gamma quotient times the original height power.
The outgoing coefficient is the width-normalized Dirichlet
series of the actual admissible residue counts. The same formula
holds for the already identified Young family when Re(s)>1.

The finite reciprocity preserves the literal residue counts
under exchange of both cusp frames, giving the original symmetric entry.

Each module was compiled with Lean 4.33.0-rc1 and Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 with warnings treated as errors.
The receipts bind source, build log and local object. The independent
declaration audit records type and proof-value edges separately.

| Scope | Axiom roots | Project declarations | Modules |
| --- | ---: | ---: | ---: |
| positive | 1 | 56 | 15 |
| expansion | 1 | 148 | 24 |
| constant | 4 | 492 | 50 |
| symmetry | 1 | 59 | 10 |

All audited roots use only propext, Classical.choice and Quot.sound.
F041 remains open at the actual spectral estimate.
