# F031 atomic proof blueprint V3 — frozen construction design (2026-12-10)

Scope: frozen manuscript F031 only. Preserve original analytic definitions and all four consumer statements. No new axiom, sorry, admit, native_decide or unsafe. This is a design freeze, not a claim of a proof.

## Evidence and immutable inputs
V2 baseline: ab10bb735b69e626952f09f96bf6e993760e6555. Exact original certificate: 11,290 remaining rows, 91,161 pieces; every row charge replays identically. Exact Q80 sum 144428569432343675334761. Historical prefix18 remains reused. 154 original root import objects and 72 historical table blocks audited. Current table prefix 41984 (9,216 nodes); remaining 154,624 table steps. Independent literal-definition replay succeeds, including all source coordinates, original rounding, log/atanh and quadrature branches.

## Frozen task graph
- F031_V3_CONSTRUCTION_GRAPH.jsonl.gz (633,538,289 bytes, SHA256 753e8b46bd6d127cf01ccbccab2162d8af11e42e208f223e93012e6051a4e472).
- Mandatory F031_V3_GRAPH_TYPE_PATCH.json: root finite type syntax correction, no mathematical change.
- F031_V3_DATA_DEFINITIONS.jsonl.gz: 341,587 topologically ordered definitions.
- F031_V3_RULE_CONTRACT.json: all 80 rules, exact inputs/output and specified proof operations.
- F031_V3_CONSTRUCTION_GRAPH_REPORT.json: family and rule counts.
- F031_V3_DATA_MANIFEST.json: identity of workspace inputs and design checks.

Every retained node has a stable ID, output proposition, rule, ordered input references, exact bindings, and explicit finite local checks. Preserve binding roles even when references are deduplicated. 83,302 unreachable diagnostic nodes excluded.

Total 5,622,728 graph nodes, of which 148 references to existing suppliers/anchors and 5,622,580 new main nodes; 9,852,097 local guard/calculation checks; 15,474,677 new logical obligations in this counting convention. This is neither the number of Lean declarations nor completed proofs. Batch many local checks without altering the per-ID audit.

## Design validation
84 abstract template/signature checks and 165 representative concrete propositions/guards passed Lean elaboration. Every retained rule covered by the contract, all data references topological, all actual numeric data independently replayed. Individual concrete proof terms have not yet been built; implementation/type-conversion or resource failures remain possible.

## Construction gate and order
Status: DESIGN_FROZEN_READY_FOR_BOUNDED_CONSTRUCTION. Start only after this freeze. Build actual original table lookup T.041985 using existing table_step and predecessor lookups T.041984, T.025600, T.025601; then remaining reachable table/point/prefix/primitive/integral/log nodes in dependency order. Geometry, piece charges, row checks and four assemblies use the same retained DAG. Group by bounded topological batches; use exact reuse and kernel-checked finite evaluations. Do not expand historical readers or reconstruct accepted analytic proofs. If any frozen rule requires a new mathematical argument, stop at that node, return it to design with its precise missing hypothesis, and version the affected graph/rule; never silently add an obligation or assumption.

For each construction batch record source identity, dependencies, node IDs, strict Lean compile, independent kernel check, axiom audit, and object hashes. Status moves to accepted only after these pass. Final roots ROOT.compact, ROOT.U0_exact, ROOT.U0_readable, ROOT.finite must be verified against original consumers. No other formula is in scope.

Workspace: /workspace/f031-atomic-blueprint-20261210. Large graph and exact data remain in that environment; GitHub records this design and identity manifest.
