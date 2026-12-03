# Original square-root twisted Kloosterman bound

The block-and-residue Gram row bound is 244 M (1 + log M) / θ
using the original first-derivative proof for distinct additive
residues and separate square-root block distances. The row
operator applies to arbitrary coefficients in their literal
original indices. The exact Taylor factorization recovers both
the exponential damping and the full square-root phase,
with total scalar majorant exp(4π).

The endpoint twisted_form_bound uses the original complete
Kloosterman matrix and the original ranges c ≤ M, λ ≥ 0
and 0 < θ ≤ 2. The finite Gram conclusions are extracted
from the archived general matrix inequalities. The literal
discrete first-derivative proof is compiled in the same overlay.

Each module was compiled with Lean 4.33.0-rc1 and Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 with warnings treated as errors.
The receipts bind source, build log and local object. The independent
declaration audit records type and proof-value edges separately.

| Scope | Axiom roots | Project declarations | Modules |
| --- | ---: | ---: | ---: |
| regular_twisted_kloosterman | 14 | 187 | 12 |

All audited roots use only propext, Classical.choice and Quot.sound.
F041 remains open at the actual spectral estimate.
