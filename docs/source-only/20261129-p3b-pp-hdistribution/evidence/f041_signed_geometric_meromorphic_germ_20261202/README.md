# Signed geometric coefficient continuation

For every nonzero signed index, the actual compact horocycle test
is the geometric series times the literal K kernel on Re(s)>1.
The same compact test is regular at every critical parameter.

The original entire K kernel has a common nonzero observation
height at the given critical point and at s = 2. Division there
gives a regular representative at the critical point and the
original initial germ at s = 2. All anchor choices across the
critical line define the same meromorphic germ off {0,1}.

The remaining comparison is the original native nonzero Fourier
coefficient identity evaluated with the same two observing frames.

Each module was compiled with Lean 4.33.0-rc1 and Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 with warnings treated as errors.
The receipts bind source, build log and local object. The independent
declaration audit records type and proof-value edges separately.

| Scope | Axiom roots | Project declarations | Modules |
| --- | ---: | ---: | ---: |
| signed_horocycle | 9 | 919 | 86 |

All audited roots use only propext, Classical.choice and Quot.sound.
F041 remains open at the actual spectral estimate.
