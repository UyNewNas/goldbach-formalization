# F041 actual full-cusp classical return — 2026-12-03

Parent: `e96efdf4097fab72258064dccbe76d426ff65aa4`. Phase I (b=3/4); shared original F041, not a relaxation of the frozen manuscript.

New declaration: `ImbalancedChen.Part3.M001.f041ActualFullCusp_packet_estimate_of_classical_inputs`.

Consumes `f041ActualMarkedRegular_level_return_of_ABL_LS` and `f041ActualExceptional_packet_return_of_ABL_A` on the same physical packet. Uses the full geometric cusp sum, the actual signed beta and Fourier phases, exact level partition and finite integration/summation, and proves the squared norm bound with factor `2*(regPrice+excPrice)`. The entire packet bound is not an input. Both prices are explicit.

External inputs remain hypotheses, not new axioms or reconstructed proofs of cited theorems. The termwise signed trace premise is consistent with Drappeau arXiv:1504.05549v4 Lemmas 4.3, 4.5 (cusp 1/z convention as specialized in the manuscript, signed indices and conjugation); the spectral normalization and large-sieve/Bessel inputs refer to Pascadi arXiv:2404.04239v3 Proposition E, Lemma D, Theorems A and J and ABL arXiv:2005.13915v1 Lemmas 3.1–3.2. No claim of a formal verification of these external sources. The actual complete compatible basis/measure and their estimates must be instantiated; the uniform price payment into the existing Fourier/physical consumer is still open. In particular the exceptional estimate uses 1≤Z; coverage of the actual dyadic levels must be checked at the consumer. No new F-formula closure claimed.

Strict verification (P2):
- Task `226e5f7a845849bfa805994740c22e4c`, exit 0, 95.49792272299237 seconds, peak 6793826304 bytes.
- Lean 4.33.0-rc1; Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
- `lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4FullCuspClassicalReturn.olean ImbalancedChen/P3BM001ActualSquareE2W4FullCuspClassicalReturn.lean`
- Strict axiom audit; `leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4FullCuspClassicalReturn` replay passed.
- Axioms: propext, Classical.choice, Quot.sound.
- SHA256: `48fd1e9f8fdfed727e754ae77b6160bda6e63c2dd20ad19a6403e1be8c4e17ae`.
- Earlier attempts `da49d1dbbce1418b8741b9f5adc54897` and `61911ffa02c04c8cba9de3d39d87abf8` failed on ambiguous scale name, explicit exponent type, conjugation constant and finite sum ordering. Corrected before the successful strict replay.
- No new numeric coverage; no whole-project CI or final DAG audit.
