# The original C high-modulus signed singleton test

The C upper-source consumer from `e51b4e57` contains the original
`jointPresievedSigma` on the same marked support above
`panModulusCutoff N L`. Its test counts single primes and uses the
same inclusive endpoint and logarithmic-integral centre as `jointAP`.

`eventually_joint_highAP_sub_smoothSingleton_logAccuracy` proves that
this sharp AP term differs from the explicit smooth signed singleton
PP test by (O_A(N/(\log N)^A)), for integer (A\ge0), at every cutoff.
The modulus set, coefficient, mask and residue are identical in the
two signed sums. The proof uses the following steps from the frozen
1106 `coef:prime-product-insertion` and `lem:current-sharp-prime`.

- BV at modulus one and the bounded prime-divisor correction convert
  the `li` mean to the exact coprime mean.
- The top step transitions from one to zero in the final
  (N/(\log N)^{A+3}) portion of the inclusive prefix. For even (N>2)
  the actual endpoint prime cannot occur. The map (p\mapsto N-p)
  sends each remaining congruence to a positive multiple of the
  physical modulus. The reciprocal-totient budget pays the mean on
  this same window.
- The verified complete-product trim cuts off the low singleton
  product at the original (N^{1-\kappa}) scale.

`eventually_original_joint_upper_with_smoothSingleton` applies the
transfer in C's upper inequality without an additional analytic
premise. The previous centre and below-cutoff payment are retained
in the same error budget. The only remaining distribution term in
this inequality is the explicit signed high-modulus smooth singleton
test. Its spectral estimate remains open, as does full F043.
The actual profile is built from the pinned smooth step. The chart
derivative budgets and the spectral use of that profile remain part
of the analytic work. No frozen formula is closed in this round.
