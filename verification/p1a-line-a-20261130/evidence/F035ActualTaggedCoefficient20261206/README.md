# F035 actual tagged coefficient checkpoint (2026-12-06)

Baseline: d92fa2386f69d57b5d4106b1f5f98a39efc77b48. Scope: existing frozen manuscript and stage I b=3/4. No statement weakening or new proof obligation. Five existing sources are unchanged; two proof bodies have only API/strict-lint corrections.

Seven modules passed strict compilation and independent leanchecker; thirteen audited declarations depend only on propext, Classical.choice, Quot.sound. Six tagged roots were inspected in the compiled environment (319 project declarations in the combined type/value graph). The proof of exists_density_difference_le_changedMass directly uses exists_actualCompiledRho_target_density_difference_bound and coefficient_error_eq_changedMass; 209 project declarations are reachable along value edges from that root.

This accepts the actual coefficient error-transport and tagged coefficient construction as local necessary suppliers, not F035/F037 or the final theorem. The actual original full historical-policy changedMass smallness, parameter order, independent reserve payment, and same-rho density cap remain open. F031 restoration is paused; no additional integral coverage or formula closure is credited. P4 gateway unavailable; reused compatible local G19 base. No broad rebuild.

## Restore

Concatenate archive-part-000.bin and archive-part-001.bin in order:
```sh
cat archive-part-000.bin archive-part-001.bin > F035-TAGGED-OBJECTS.tar.gz
sha256sum F035-TAGGED-OBJECTS.tar.gz
tar -xzf F035-TAGGED-OBJECTS.tar.gz
```
Expected SHA-256: db0a0085d6241ec10021b8746d4ead853b9bd5bdc7444832d21ca83327845f4a.
The archive contains seven compiled project objects, available associated files, exact sources, declaration graph, logs, and a per-file manifest. It requires the compatible external base identified in VALIDATION.json and TAGGED_VALIDATION.json; it is not a standalone full Mathlib archive. All archived file hashes were verified by extraction before publication.
