# Native Young parameter and scattering input

At each original native cusp, the same finite Cramer expression
is differentiable at every point 1/2+it, including t=0. The
combined type test checks the initial function, critical-line
differentiability and its continuous, measurable quotient pullback
at the same native cusp.

The original zero Fourier coefficient uses the exact Gamma quotient
and the physical height power. The real beta integral is continued
on the defining complex half-plane, for the same power kernel as
the exact nonzero K branch.

Lean 4.33.0-rc1 and Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1
were used for all warning-fatal builds and independent kernel replay.
The receipts bind the sources, build logs and local objects. Each graph
records declaration type edges and proof-value edges separately.

| Scope | Axiom roots | Project declarations | Modules |
| --- | ---: | ---: | ---: |
| parameter | 4 | 232 | 22 |
| zero_power | 1 | 68 | 7 |

All audited roots require only propext, Classical.choice and Quot.sound.
The exact F041 medium spectral bound remains open. No frozen formula is counted here.
