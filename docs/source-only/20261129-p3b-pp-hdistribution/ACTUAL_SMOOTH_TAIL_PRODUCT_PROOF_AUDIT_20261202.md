# Actual smooth-tail product and modulus comparison

The frozen appendix at `b09e5791235ea2249ebc100db9d728251b276efa` removes the original moduli with a large smooth part. `smoothTailSignedError_norm_le_modulus_sum` preserves the original signed three-factor weights and groups their absolute contributions at the physical product $\ell=q_1q_2q_3$. Two free factor labels inject into $\mathrm{Div}(\ell)^2$. Nonzero coefficient rows supply the signed residue's primitivity. Divisibility of the canonical smooth part transports each original $q_2$ or $q_3$ tail to the same cutoff at $\ell$.

`actualDiscrepancy_norm_le_smoothTailProductMoments` keeps the original product carrier $v=nm\le4x$. The actual alpha/beta fibres and divisor-bounded beta give the weight $\tau(v)^{B+1}$. The primitive progression uses the signed original residue, and the original real totient denominator multiplies the ordinary product moment.

`exists_actualSmoothTail_norm_le_rankin_sum` combines these exact finite steps with the proved primitive divisor moment and the original admissibility margin. The reciprocal totient adds one divisor factor. The actual global signed tail is bounded by

$$
Cx(\log x)^E\sum_{\substack{1\le \ell\le x\\y<\operatorname{sm}(\ell;z)}}
\frac{\tau(\ell)^3}{\ell}
$$

at the manuscript's $z=x^{1/(\log\log x)^3}$ and $y=x^{1/\log\log x}$. The proof uses positivity only for the absolute weighted carrier extension.

## Verification

Pinned Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

| Module | Exact source SHA-256 |
| --- | --- |
| `P3BM001ActualSmoothTail` | `bbcef3657c46de5fafc6ad61ba38308a09d04ccb96aff2152e16d2b8e2d8b678` |
| `P3BM001ActualSmoothTailEstimate` | `c8283e6209944993eae0da9eb9a29277d077cd3473490f49583f804b7256928f` |

Cloud Compile Private job `83e53acaa4594600b843aaf70443b38a` exited 0 in 75.82 seconds after exact target compilation, all six `#print axioms` checks, independent target replay and Lake target checks. The two object SHA-256 digests are `bee8feab9f33a330e383020a126946443bd39d8f3d6c835bbf9272a99eaeb1de` and `8f701e11112ec2e339d48457ad3e7b2eb91d053929139c1987aa670de66a3d03`. The public declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
