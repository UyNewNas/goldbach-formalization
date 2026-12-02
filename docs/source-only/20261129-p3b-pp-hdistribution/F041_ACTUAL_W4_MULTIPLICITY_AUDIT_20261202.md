# F041 actual beta second moment and polynomial-scale payment

Base commit: 921a5081d288e4bad6646cb9e8441bf4d74d12a9. Frozen source: UyNewNas/chen-imbalanced-semiprimes@a988cba584d803ae2856a0de50efb582f4f3dd6a, analytic-appendix.tex ana:beta-definition, ana:multiplicity-bound. F041 remains OPEN.

Reused exact existing repository Part3LichtmanSignedDifferenceMultiplicity.signedDifference_multiplicityL2_bound, with its full positive-f signed-difference collision count and strict support cutoff. Rebuilt the exact pinned existing source together with Part3ActualLargeGCDBetaMass. No new assumption or external theorem boundary.

New actual proofs:
- f041ActualBeta_eq_active: remove zero weights outside the actual residue coprimality and nonzero signed frequency gates.
- f041BetaPositiveTuple_output and f041BetaPositiveTuple_mem: the literal active signed-f labels map into the manuscript positive-f tuple carrier, negating both h labels for f<0 and preserving the signed output y and product z. Keep an independent Bool sign to prove injectivity, including recovery of the actual signed frequency offset.
- f041ActualBeta_norm_le_twice_multiplicity: actual coefficient norm bounded by twice the exact positive-f multiplicity; both f signs remain in the physical block.
- f041ActualBetaL2_le_four_source and f041ActualBetaL2_bound: literal image sum at nonzero multiples of nu is bounded by four times the proved source L2. Explicit bound 2304 D^5 J (1+H/S)(HS)^2 F/nu; zero for nu>=8FHS. Here D is the finite divisor maximum and J is harmonic floor(2S). H>=1 for the source estimate, S>=1 and F>=1.
- f041MultiplicityCost_subpower and f041ActualBetaL2_subpower: pay the entire divisor/harmonic factor with uniform C*x^epsilon under the original polynomially bounded scales, with fixed L>0 and S,H,F<=x^L; choose delta=epsilon/(4L). The actual W4 coefficients remain the original ones. Constants depend on epsilon and L.

Scope: the full W4 diagonal budget, physical occupied-block H/F/S cap application (including the short H case), global block/logarithmic costs, spectral return and the final F041 bound are not yet established here. No complete locked F formula closed.

Strict build of both new modules passed; 8 new public proofs and the reused multiplicity theorem use only propext, Classical.choice, Quot.sound. All six target/newly reused modules independently replayed with leanchecker; strict Lake source checks for both targets passed. Initial audit exit 1 was the fingerprint coverage assertion for two additional existing transitive imports, not a Lean failure. Their exact repository blobs were checked and both independently replayed in supplemental audit job d8623995032441fc8b443ca87a6fce06 exit 0. Final 76-module local import closure and fingerprints verified, including 74 existing/reused modules and two new targets. External goldbach local-change warning and nonfatal ring suggestion preserved in logs; no full external rebuild claimed.
