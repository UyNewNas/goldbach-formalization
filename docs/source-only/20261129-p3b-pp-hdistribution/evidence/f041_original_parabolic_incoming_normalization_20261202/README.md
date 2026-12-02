# Actual incoming normalization in every native cusp frame

The literal primitive rows at zero first coordinate are (0,1)
and (0,-1), with identical class indicator in the observing frame.

The genuine normalized signed remainder tends to zero by domination
by the summable physical primitive lattice at fixed height one.

The same normalized cusp Eisenstein function has incoming amplitude
exactly one at its own native cusp and zero at every other cusp
for every real parameter s>1. The original finite cusp combination
recovers its actual coefficient and has linear independence.

The actual character oldform then recovers the original displayed
cusp coefficient at every integral observing frame. The result uses
the same original oldform expansion, level divisibility and width.

Lean 4.33.0-rc1 and Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1
were used for all warning-fatal builds and independent kernel replay.
The receipts bind the sources, build logs and local objects. Each graph
records declaration type edges and proof-value edges separately.

| Scope | Axiom roots | Project declarations | Modules |
| --- | ---: | ---: | ---: |
| parabolic_zero_rows | 2 | 34 | 7 |
| parabolic_growth | 3 | 43 | 6 |
| parabolic_incoming | 3 | 148 | 20 |
| parabolic_oldform | 1 | 209 | 24 |

All audited roots require only propext, Classical.choice and Quot.sound.
The exact F041 medium spectral bound remains open. No frozen formula is counted here.
