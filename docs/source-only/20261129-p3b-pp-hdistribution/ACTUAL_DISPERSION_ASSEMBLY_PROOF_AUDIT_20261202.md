# Original Gevrey variance and Cauchy assembly

The actual $S_1$, $S'_2$, and $S'_3$ estimates use the same primitive smooth q carrier, the original dyadic d and r carriers, and the fixed Gevrey cutoff. The weights $1,-2,1$ cancel the shared principal mean exactly in the real variance. The actual principal variance and the signed, normalized E1 and E2 terms remain in the conclusion.

For an admissible atom, the original size inequality gives $U^2\le x=UV$ and thus $V\ge\sqrt x$. This pays the $S_1$ logarithmic factor. An occupied block satisfies $YR\le4x^{1-9\sigma}$ from its original active Lambda factor witness, and the $S'_2$ boundary term with $\varepsilon=\sigma$ fits the same logarithmic budget. On an unoccupied block the cross term, principal mean, and retained E1 vanish. The $S'_3$ comparison uses the verified estimate in `P3BM001ActualSquareEstimate` with its exact retained E2.

`exists_actualDyadicDeletedVariance_fixedCutoff_log_saving` gives the variance error for every chosen logarithmic accuracy. `exists_actualDyadicSignedBlock_fixedCutoff_cauchy_E1E2` then uses the original Cauchy multiplier, the cutoff plateau and nonnegativity, and the already identified linear correction. The principal variance and both nonzero modes still require their analytic bounds for the full medium estimate.

## Verification

- Source [P3BM001ActualDispersionAssembly.lean](ImbalancedChen/P3BM001ActualDispersionAssembly.lean). SHA-256 `f4877c541b14d284359b35e8e109281f8e5224c031a6aa7b5d3b541080cae749`, Git blob `a6222b06c82ec6c900c3b93b3283cdd1e680cb5e`, and output object SHA-256 `ac52f08b98d0ad501f6cbc834b19b03b54c4c3928a581b3f682ad4294bd95fdc`.
- Cloud Compile Private pinned environment job `e5e51624307249378a4be168c9e8381e` exited 0 after 40.41 seconds. `lean -j2 -M12000`, both public `#print axioms` checks, `leanchecker --verbose` of the target, and the focused `lake env lean` target all passed. Both declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
- The job consumed `P3BM001ActualSquareEstimate.olean` with SHA-256 `0fe2f22d38d8c0ed12fe0c2888e11cb9a32e1ea461bb206faddd99bc46c84be0` and `P3BM001ActualSquarePayments.olean` with SHA-256 `f483f3208fa69faa0856173359ed029e80e98eca032d9ed7dbd82c3b8b15f42a`. Replay scope was the target and the pinned import environment.
