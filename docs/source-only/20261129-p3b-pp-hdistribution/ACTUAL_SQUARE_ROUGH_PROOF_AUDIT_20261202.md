# Actual S3 rough-modulus payment

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa` requires both exact-product exclusions before rough-modulus removal. `actualSquareRoughRejected` is the original complex term with those exclusions on the actual primitive smooth q carrier, original half-open d, r, and s, and the original Gevrey samples. The exact physical classifier routes an active row to the shifted-square branch when the witness divides $\ell=qd$ and to the shared $\ell p$ congruence otherwise.

- `squareRoughOutside_shiftedEnergy_le` uses the strengthened congruence to count the other alpha label and bounds its energy by the mixed moment with product exponent one and shift exponent nine.
- `squareRoughInnerRetained_count_le` gives the unweighted count $(4U/Y+1)H^3\#E$ for cutoff $H$ and actual exceptional product set $E$. The signed square event from the original right progression has $\#E\le \lfloor5x\rfloor/(\lceil z\rceil-1)+\lfloor5Y\rfloor$.
- `squareRoughInside_shiftedEnergy_le` retains the exact square count at low divisor complexity. At high divisor complexity, the two shifted arguments remain nonzero and both sides are accounted for by a symmetric mixed moment.

Writing $K=4U/Y+1$, the inner estimate is

$$
2K H^9\#E + \frac{4K}{H}
\sum_{\substack{1\le v\le 5x\\v\ne\mathfrak a}}
\tau(v)^4\tau(|\mathfrak a-v|)^{16}.
$$

The nonzero shift and original class conditions hold in every step. Choosing $H$ from the verified mixed-moment exponent and the desired logarithmic saving pays the tail. The original $Y/U$ reserve and the rough cutoff pay both terms in the count. `exists_actualSquareRoughRejected_fixedCutoff_log_saving` combines both exact energies into an arbitrary-log bound $C_A VU^2/(Y(\log x)^A)$ for the original complex rejection.

The retained part carries the explicit reciprocal rough-cutoff factor. The proved all-row logarithmic bound uses an $A$-dependent divisor threshold. A single fixed-exponent $1/z$ weighted bound for the full rough rejection remains open.

## Verification

Pinned Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

| Module | Exact source SHA-256 | Cloud Compile Private job |
| --- | --- | --- |
| `P3BM001ActualSquareRoughInnerCount` | `19d9cc4dbaf42a780b24865f2239525aa3eb2fcbaaf7b7ec0a4fc7dd888bf32e` | `9b05c4301b0947e798727cecdd5f413f` |
| `P3BM001ActualSquareRoughOutside` | `8b04514013e595d2a8268fab5907be19174235965654b655544dc2eddb1cab27` | `8b3ccad2037f4ddcb18cc9d930c872ba` |
| `P3BM001ActualSquareRoughInner` | `41f70e652fe99b2c48971c908bba9425d0b3ad89f0bb35781af851def4bab6af` | `682bcfe03cb34958b5c12a6121d67bbf` |
| `P3BM001ActualSquareRough` | `564f9168277758be42d90065e18b1c03d12bd77ea41df654e6e00fd2bcad600f` | `682bcfe03cb34958b5c12a6121d67bbf` |

These jobs exited 0 after pinned target compilation, `#print axioms`, independent target kernel replay, and Lake target checks. The inner and signed assembly object SHA-256 digests are `f42c8dc1c1e6235f0deeafb767d28894091b18a3ef3206b603e748e0f8905246` and `a58360ce2a0e81b90d7d1286825c6603e5e304fc5fedfdf912e9abd608516653`. All sixteen public declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

The original rough rejection is now paid to arbitrary logarithmic accuracy. The quantitative E₂ spectral estimate remains open.
