# Actual nonprincipal lattice on a fixed horizontal line

The bounds use the real lattice seed at height `q * y` and real-coordinate radius
`q * A`. This gives one summable majorant for the actual weighted terms on
each compact horizontal interval. The original lattice sum is continuous and
one-periodic on the entire line. Periodicity uses the exact reindexing
`(c,d) ↦ (c,d+c*q)`, preserving the original character weight.

The source was compiled with Lean 4.33.0-rc1 and the pinned Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`. Three exact roots were audited and
the new module was independently replayed. The F041 medium estimate remains open.
