# F041 opposite-sign Bruhat coordinates and absolute mass

The original change of variables uses `x = a sinh(v)` and `q = 4π sqrt(a) cosh(v) sqrt(b)` for each positive $a$. The signed radial kernel keeps the phase `exp(i (2πa-2πb) sinh(v))`. The two Jacobians give the factor `amp(a) amp(b) / 2`. Lean verifies both the complex integral identity and the identity for the nonnegative mass.

The absolute-mass proof uses the positive support floors of the two actual compact probes and the B42 bound for the same complex-order $K$ integral. It proves integrability for the original and transformed kernels under positive height measure, Lebesgue measure on the middle coordinate, and positive height measure on the last coordinate. The coordinate reversal preserves that product measure.

The remaining negative identification needs the opposite $K$ product identity and its application to the original order probes. No complete frozen formula is closed by this stage.
