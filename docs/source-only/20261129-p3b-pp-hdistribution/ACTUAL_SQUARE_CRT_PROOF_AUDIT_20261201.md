# M-001 actual S3 finite partition, CRT, and clean zero frequency

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa` specifies the order of the `ana:clean-set` deletions and the CRT step for the two physical progressions. This stage keeps the primitive smooth q carrier, the original half-open dyadic d, r, and s carriers, the original alpha coefficients, both literal Lambda factors, and the same Gevrey cutoff.

- `actualDyadicDispersionS3_eq_squareSum` expands the real S3 prime into the signed ordered rough and alpha pairs. Both exact-product exclusions stay in `actualDyadicDispersionS3_eq_clean_restored_add_rejected_sub_exact` throughout the modulus, common-alpha, and near-diagonal deletions. The equality correction inside the clean restored part is the union of the original two equalities. For positive separation, they are disjoint on the actual sample carrier.
- `actualDyadicSquareSum_clean_restored_eq_crt` uses the actual primitive residue to derive the common alpha class modulo ℓ. The clean coprimalities give gcd ℓ and physical modulus ℓrs. `actualDyadicSquareSum_clean_restored_eq_zero_add_nonzero` applies Gevrey Poisson on the original smooth m carrier and keeps both signs in the nonzero series.
- `squareCRT_residue_modEq_reciprocal` identifies the constructed signed CRT representative with the manuscript's explicit inverse residue. `squareCRT_stdAddChar_eq_reciprocal` expresses its phase as the two physical reciprocal characters at moduli ℓr and s.
- `actualDyadicSquareZero_eq_cleanGram` gives the exact physical zero coefficient as $V\int\psi$ times the existing clean Gram block on the actual carriers. Original rough support proves that the Gram mask at $\lceil z\rceil$ selects the same labels.

## Verification

Base `f52c137c3`, Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

| Module | Exact source SHA-256 |
| --- | --- |
| `P3BM001ActualSquare` | `73397a20ab972f74342e589fe855d668de14416743c687975e110e0a30780fe2` |
| `P3BM001ActualSquareCRT` | `c088de3869e66ef57a15ac6ba639e9e11a9d4417b9a0b5a2816e947426d051ef` |
| `P3BM001ActualSquareZero` | `0b9766e679e1daf8035feb6802ce52065e02d95f1a95aed4b29ad3c9fc1ee242` |
| `P3BM001ActualSquareCRTPhase` | `22445735aca0d9990d977beedecb4942d4b076ce72b99d1bd6dfc98faf9712a7` |

Cloud Compile Private 8e1da5a7 jobs `1d73569e1abe4440962b9db42170cb84` and `472610eab60c4e3db73538dc2e867775` performed the pinned `lean -j2 -M12000` builds, checked all 22 public declarations, replayed the four exact target modules with `leanchecker --verbose`, and reran the targets through `lake env`. The declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The actual physical $S'_3$ finite-to-CRT equations and clean zero identification are established. The original physical rejection and equality-restoration budgets, the quantitative zero-to-full-Gram comparison on the actual carriers, and the nonzero E₂ spectral estimate remain open.
