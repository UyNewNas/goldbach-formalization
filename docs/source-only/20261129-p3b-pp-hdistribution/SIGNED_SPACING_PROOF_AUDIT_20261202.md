# M-001 signed spacing verification

For the first signed substitution in the frozen analytic appendix, put
(f=(n_1-n_2)/(qd)). The four declarations prove exact integral division,
recovery of the physical (q) for a nonzero difference, both interval
bounds for (|f|), and exact cancellation in the ZMod reciprocal phase.
The hypotheses in these finite statements are the local congruence,
size, and unit conditions. The actual retained prefix consumer and the
spectral smallness estimate have separate proof obligations.

- P1 job `job_a057e8200bcf44cfb7a5d3c3740955d9` exited 0.
- Lean 4.33.0-rc1 `62eed1db4d67327ec8120be05f1a1b0847d74561`.
- Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
- Source SHA-256 `a49e5439c1e498212e44d964470f7881419b33f98416b79c54d742007e7ee0db`.
- Olean SHA-256 `561d4aa6aee81e724131dd397d2819e202d8c9bd92e935095d5e4b3ed82f975f`.
- Strict Lean compilation, `leanchecker --verbose` replay, and a separate
  pinned `lake env lean` check passed.
- `#print axioms` audited each of the four declarations. The union of
  dependencies was `propext`, `Classical.choice`, and `Quot.sound`.
