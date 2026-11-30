# P1.4 conditional owner-gate and indexed global-bank proof (2026-11-29)

**Scope:** Two more original-source-index gate modules added to Draft PR #20, without modifying the existing source-only `P1HistoricalFifthIndexedOwnerArchive` or any active P1–P5 worktree.

### P1HistoricalFifthLicensedOwnerGate

- Extracts the existing `licensedOwners` two-gate finite filter from the source-only historical owner module, but uses the already proven `sourceRow_eq` boundary to avoid elaborating the whole archived list.
- Each selected label belongs to the original adopted set, has the original `maskSlots`, comes from a `decodeFifthRows` witness attached to the **same** indexed source row, and the resulting row passes **both** `gateCheck 0` and `gateCheck e`.
- Checked declarations: `licensedOwner_adopted`, `licensedOwner_gate_zero`, `licensedOwner_gate_buffer`, `licensedOwner_decoded`, `licensedOwner_same_row_both_gates`.
- Local Lean 4.33.0-rc1 compilation, `.olean` generation, `leanchecker`, and `#print axioms` succeeded. Source SHA256 `59951bd72882baa61794ae0dc0f9b7395d92715ccd32fc450f27790d008bdb03`; object SHA256 `bd7193b70b79bd8fa0299ae5238dffe7a7f791585d093e5509a74b000628267f`.

### P1HistoricalFifthGlobalOwnerGate

- `indexedLicensed : Finset (Fin 292633)` is made irreducible for compilation, **with a verified equality theorem** to the original `P1HistoricalFifthIndexPartition.licensedIndices`; no data is replaced by an assumed provider.
- `globalOwners` and `licensedRows` aggregate the same per-index licensed owners without discarding the original source index. 
- `globalOwner_source_and_gates` and `licensedRows_source_index` produce indexed decoded-row witnesses from the *same* source row, preserving original mask and gate conditions. 
- Local Lean 4.33.0-rc1 compilation, `.olean` generation, `leanchecker`, and `#print axioms` succeeded. Source SHA256 `abe0e0a227e349200c060eb02aba9cc75d33807f1ef66db806a7225ab0b57e48`; object SHA256 `4f06a451ab8854f55ef64b450d60907cc67eaa95173300037290bc8f111d27f3`.
- All transitive axioms are among `propext`, `Classical.choice`, `Quot.sound`. No `sorry/admit/axiom/unsafe/native_decide`.

### Limitations — **P1.4 is not closed**

These are *conditional membership and source provenance* results. **None proves** that any specific original fifth row/owner is accepted, that a nonempty Full87 winner exists, dynamic Q3/Q4 and parent/action completeness, real NPY byte identity as a Lean theorem, or the original signed gain and independent reserves. The source-only original IndexedOwnerArchive remains uncompiled and must later be replaced by imports/aliases to this audited leaf chain, rather than maintaining duplicate definitions.

**Receipt classification:** compiled isolated modules with local kernel replay; full Draft PR CI and combined P1–P5 verification remain independent gates.
