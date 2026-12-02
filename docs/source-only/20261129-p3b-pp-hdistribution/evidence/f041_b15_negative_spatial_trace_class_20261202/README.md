# F041 B15 negative marked trace class

The finite spatial packet estimate keeps the original support, signed indices, conjugate coefficients, and the infinity and cusp-one representatives. It bounds each packet norm by a constant times `exp(12|i|)` for its corresponding logarithmic center. The constants are sums of the individual probe prices weighted by the norms of the actual coefficients.

The named B15 vectors use the original positive common block and the same negative signed dyadic level fiber. The coefficient family is the existing `c l Y₀`, with `Y₀ = spectralScale (a.residue.natAbs : ℝ) (2^j : ℝ) Y Z (2^p.2.1 : ℝ)`. The original `absolute_centers` theorem with exponent 12 proves summability of the coefficient norm times the product of the two spatial packet norms. The required positivity follows from membership in the actual level carrier and the nonzero residue.

Both new modules compiled and independently passed `leanchecker`. The three audited theorem roots use only `propext`, `Classical.choice`, and `Quot.sound`. The declaration graph records separate type and proof-value dependencies for 623 project declarations in 78 modules.

This package supplies absolute trace class for the negative marked B15 branch. F041 regular and exceptional spectral estimates and their loss budget remain open.
