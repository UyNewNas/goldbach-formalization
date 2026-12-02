# Actual nonprincipal Fourier identification and Young continuation

The comparison starts with the archived T08 character-weighted lattice
on the original period. Integrated absolute convergence interchanges the
horizontal integral and the sum over both oriented coordinates. Negation
on both coordinates identifies the two nonzero row signs, the zero row
vanishes for nontrivial conductor, and the original factor 1/2 cancels.

The nonzero mode is the original finite divisor sum over the divisors of
the absolute frequency, with the actual signed quotient in the character.
The zero mode vanishes. Applying the same Gamma, pi, conductor and Gauss
factors to the original physical lattice gives its actual completed coefficients.

Pointwise unit-circle Fourier inversion identifies the same entire
completed family with the physical completed Eisenstein series for
Re(s)>1. The regular Euler-factor reciprocal and the original Gamma
factor recover the primitive family. The same original Cramer matrix
then identifies its continued D terms on their defining half-plane.

This identification is transported over the original conductor slot
and finite character inversion to each native projective cusp. The
output is the original normalized cusp Eisenstein function for each
choice of integral frame on Re(s)>1.

Lean 4.33.0-rc1 and Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1
were used for all warning-fatal builds and independent kernel replay.
The receipts bind the sources, build logs and local objects. Each graph
records declaration type edges and proof-value edges separately.

| Scope | Axiom roots | Project declarations | Modules |
| --- | ---: | ---: | ---: |
| coefficients | 5 | 228 | 24 |
| initial | 4 | 650 | 56 |
| cusp | 3 | 692 | 57 |

All audited roots require only propext, Classical.choice and Quot.sound.
The exact F041 medium spectral bound remains open. No frozen formula is counted here.
