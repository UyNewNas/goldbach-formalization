# F041 same-representative Fourier comparison

For the same quotient vector and its almost-everywhere lift, the literal signed Fourier coefficients agree with the accepted `frameFourier` on one conull set of positive heights for all integer modes. The proof uses the original normalized cusp scaling, the actual hyperbolic-to-real coordinate measures, the half-open period interval, and the phase `fourier (-n)`. This supplies the conull comparison used in S20 `basisModes_ae_original` once the original smooth profile is supplied.

The source compiled and independently passed `leanchecker`. The audited theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. The graph retains separate type and proof-value dependencies for 31 project declarations in 9 modules.

The exact `actualCuspHilbertBasis` source and same-basis normalized Whittaker coefficient feed are still pending. This package supplies a required analytic step for the discrete branch and closes zero frozen F formulas.
