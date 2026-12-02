# F041 invertibility of the original Young dilation matrix

The archive's `kernelMatrix` is the exact finite matrix on the original divisors of the occupied level. Its two entries are the original character twists at the quotients by their gcd. `divisorKernel_factor` gives the original factorization by the common divisor, the multiplicative Euler diagonal and both unchanged twist factors. The matrix factorization uses the original unit triangular divisor matrix on both sides of that diagonal.

`kernel_det_ne_zero` proves that every original diagonal factor (1-\chi(p)^2 p^{-2s}) is nonzero for \(\Re s>0\), including the actual critical line and (s=1/2\). It allows all original characters and all positive divisor levels. `original_dilation_matrix_inverse` supplies the two inverse identities used by `criticalD_initial` with this same finite matrix.

The previously accepted exact (D\) and finite cusp inversion remain the target. The exact oldform-to-(D\) system and the continuation/initial equalities for those oldforms remain to be proved. F041 stays open, with no newly closed frozen formula or numerical certificate.
