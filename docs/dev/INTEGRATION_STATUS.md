# dev: P1–P5 source integration baseline (2026-11-29)

**Status: source assembly, NOT a kernel-verified proof or full module build.** No axioms, sorry, admit, native_decide or unsafe are introduced here.

- Base: `work/p2-formal-proof` at `a929011ec95843553fc2e10b7291c8077e0952c0` (3732 tracked Lean files below ImbalancedChen/).
- Non-overwriting additions: 88 Lean files from existing Git blobs; provenance is recorded in `INTEGRATION_MANIFEST.json`.
- Source counts: codex/p3-continuation-20261124: 74; integrate/p1-closed-nodes: 2; integrate/p2-closed-nodes: 8; integrate/p3-closed-nodes: 3; integrate/p4-closed-nodes: 1.
- Existing-path changes not overlaid: 142; see `CONFLICT_CANDIDATES.tsv`.
- Competing new-path candidates: 0; first source retained and candidate recorded.
- P1 and P5 current live branch differences remain pending signature/compilation review; nothing has been silently overwritten.

## Final goal

The 2026-11-06 manuscript's `b=0.74816865` lower bound `D_b(N) >= 10^-6 H_N` requires a concrete P1–P5 dependency closure into existing P6 terminal adapters. Existing `CurrentMainTheorem.current_theorem_1_1_of_manuscript_bounds` and P6 adapters are conditional: all analytic inputs must be proved rather than hidden.

## Minimal unresolved analytic obligations (starting checklist)

1. **P1**: Instantiate the real historical/full row library, fourth/fifth signed limits, joint mesh ownership and actual signed gain; remove free-row and selected-only inputs.
2. **P2**: Connect numeric certificates to actual integrals, full rows, required strict coefficient margin and certified winner indices.
3. **P3**: Prove the genuine uniform signed prime-product/distribution estimate for the exact physical carrier and coefficients; finite Fourier/Kloosterman identities alone do not discharge it.
4. **P4**: Derive the real bad-count upper bound using actual density, source geometry and matching P3 signed PP bound.
5. **P5**: Discharge all eleven Chen Upsilon mean estimates and prove the signed coefficient inequality with the real certified rows.
6. **P6**: Reuse existing `P6ActualP4BP5Endpoint` or `P6UniformPPP5Endpoint` to close the literal 2026-11-06 conclusion, with no remaining supplier hypothesis.

## Workflow

First compile isolated imports, then instantiate concrete suppliers, then build a minimal terminal entry. Do not treat SOURCE_ONLY/UNCOMPILED or copied files as kernel-verified. Preserve the manuscript/input boundary; no new axiom, sorry, admit, native_decide, unsafe or unrelated theorem. Prior project worktrees and branches are untouched.
