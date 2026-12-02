# F043 two-long signed Brun estimate

This is the two-long arithmetic input of the frozen manuscript, coefficient
appendix `app:brun`, used inside `eq:current-PP`. The proof keeps both
right-closed intervals, the Brun rough indicators, one signed complex
coefficient on each modulus, and the exact primitive coprime mean.

`P3BSharpTwoLongReserve.eventually_twoLongJointSignedError_logAccuracy`
accepts any finite set of positive target-coprime moduli bounded by
`floor (N^(3/5))` with coefficient norms at most one. The completion
budget has exponent `9/10 + 1/50 + 1/20 = 97/100`. The primitive mean is
paid separately using the joint mass of the two intervals and the short
coefficient. The original compact theorem retains its exact exported
signature and now instantiates this estimate on its own active moduli.

The existing sharp completion, signed Mellin and exact-mean proofs supply
the mathematical argument. The two scalar estimates in
`Part3BrunScalarBounds` reuse the proofs in
`Part3RoughAuxiliarySWNormalization` and `Part3LongSlotBrunNormalization`.
This allows the Brun estimate to compile with Mertens and logarithm
asymptotics without rebuilding the unrelated auxiliary SW chain. Eleven
other freshly built inputs to the two-long estimate match Git blobs
already present on the B branch. Their exact locations and source/object
hashes are recorded in `compiler/source_object_bindings.json`. Other
imported objects are the fixed ordered native B environment.

F043 remains OPEN. This supplier processes the actual signed two-long
branch once the selected/complementary short factors and original
Full87 modulus gates are supplied. The complete signed estimate still
requires the other branches, including F041 medium. This packet accepts
no additional frozen formula, S1 variant, or numerical certificate ID.
