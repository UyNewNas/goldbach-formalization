# F041 original native cusp independence

The original Young cusp family is meromorphic at every physical upper-half-plane point. Its reciprocal Dirichlet factor and Cramer denominator retain the actual level and conductor, including the conductor-one branch.

At the real parameter two, the evaluation matrix at the actual native cusp frames tends to the identity as the common height grows. One physical height therefore makes the determinant nonzero at two. Meromorphic isolated zeros then give a countable exceptional set on the literal critical line. The resulting physical cusp family is linearly independent almost everywhere for Lebesgue measure.

The five public statement headers match T08's `Part3ActualCriticalCuspEvaluation.lean` in source archive commit `4b9d2e95b777634723f400450ac4fdd4e7c37509`. The proof reuses the accepted B76 parabolic incoming limit, the B75 original Young parameter continuation, and the previously verified definition of the critical point. The Lean 4.33.0-rc1 build with warnings treated as errors, transitive axiom audit and independent kernel replay passed. The physical span product in `Part3ActualYoungFormalClass` directly consumes this result. The complete actual F041 spectral estimate remains open.
