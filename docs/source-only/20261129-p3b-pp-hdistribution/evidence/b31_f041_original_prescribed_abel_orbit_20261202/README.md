# F041 original negative-test orbit inversion

The two modules use the signed original Gaussian height from B28 and the same
`spectralTest ell Y` from B22. The physical plane integral is absolutely
integrable for every positive product parameter. With the original positive
height measure, two Fubini exchanges identify it with the real slope integral.
A change of variables on positive slopes and evenness give the Abel convolution.
The original orbit normalization then recovers `spectralTest ell Y q` for every
positive `q` and `Y`, including both support endpoints.

The archive source of `Part3OriginalAbelOrbit` also contains a marked rank-one
phase theorem. That theorem is outside this slice and remains in the archive.
Its connection to the actual B15 mixed quotient, the global exchanges and the
signed spectral bounds remain required. F041 remains OPEN. This slice closes
zero frozen F formulas, zero S1 variants and zero numerical certificate IDs.

The toolchain, archive byte bindings and fixed B28 provider are recorded under
`compiler/`. The three audited theorem roots use only standard Lean axioms.
Each new module has a fresh native build and its own independent kernel replay.
