# F041 common physical probes after signed height dilation

The two original `common_orderProbe` and `common_radialProbe` statements are compiled on the actual scaled seed, Whittaker probe and critical-line order. The first identifies the order probe after height scaling by `|m|` for every nonzero signed `m` and every complex order. The change of variable preserves `y⁻² dy` and the `sqrt(y)` coefficient. The second specializes the same equality at `criticalPoint t - 1/2`, retaining the original continuous radial probe.

The source is extracted from `Part3OriginalContinuousPoincarePackets.lean` at archive commit `4b9d2e95b777634723f400450ac4fdd4e7c37509`, lines 51–86. It imports the already verified scaled seed and opposite-sign probe declarations. The proof uses the archived change of variable with parser and tactic adjustments for Lean 4.33.0-rc1.

The target compiled with warnings treated as errors and passed independent `leanchecker` replay. Both roots depend on `propext`, `Classical.choice`, and `Quot.sound`. Separate type and proof-value edges cover 12 reachable project declarations. The roots are necessary inputs to `basis_packet_inner` and `packet_spectrum` in the original discrete and continuous packets. F041 remains OPEN. Newly closed frozen formulas, first-stage variants and numerical certificates are 0 / 0 / 0.
