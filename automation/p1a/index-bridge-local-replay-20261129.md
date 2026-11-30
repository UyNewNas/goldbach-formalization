# P1.4 isolated positional index + finite licence partition

Source base: `chatgpt/p1-4-rawbox-acceptance-20261125`, branch `audit/p1a-index-bridge-20261129`.

Lean: **4.33.0-rc1**; Mathlib: `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.

## Isolated P1 private-compiler receipt (2026-11-29)

- `P1HistoricalFifthIndexBridge.lean`: elaboration and `.olean` generation succeeded, 3 named theorems. `leanchecker ImbalancedChen.P1HistoricalFifthIndexBridge` succeeded, source SHA-256 `c4f991101be4eb04287aac6fbacf2d8d828711adb3aa091400a5c0bc9eba96ce`, `.olean` SHA-256 `c39aaa4efa31a4cea543387e0f4098a2db42a98a71c5752d56aa682d90ac3323`.
- `P1HistoricalFifthIndexPartition.lean`: elaboration and `.olean` generation succeeded, 4 named theorems. `leanchecker ImbalancedChen.P1HistoricalFifthIndexPartition` succeeded, source SHA-256 `f17f01b19abcd20fab69a88e83f89998d3e5ad9a90c0f765bdf5e36556d5c370`, `.olean` SHA-256 `7eb5b48492c051dd74c10aca8a69768569ccffa10dc03f6504e8c557a70e6aa8`.
- `#check` imported each `.olean` and `#print axioms` for all seven theorems, whose transitive axioms were a subset of `propext`, `Classical.choice`, `Quot.sound`.
- The local compiler used existing pinned `.olean` dependencies via a scratch overlay; these receipts are **local-scope module verification** and not combined P1 integration acceptance.
- CI on this branch separately builds/checks both modules; the result must be inspected before promoting any production claim.

## Indexed typed decoder bridge

- `P1HistoricalFifthDecodedIndexBridge.decoded_actual_iff_source_index` states that a row is in the **actual typed archive decoder** iff it comes from a decoded row attached to some original `ArchiveIndex`.
- The proof uses a generic positional-witness implication and instantiates it with the already checked `source_member_iff_index` result. It does **not** evaluate the 292,633 literal rows or assert any Full87 owner/gate acceptance.
- Isolated Lean 4.33.0-rc1 elaboration, `.olean` generation, `leanchecker`, `#check` and `#print axioms` all succeeded.
- Source SHA-256: `e77f9247c72dcdab9a051064a32fabf89678cee2f07765cb04f165f816c457e0`.
- OLean SHA-256: `4233939bfe94e048425a5ced46bc3e3a5d255d97e4f415e99954d605120a603d`.
- Transitive axioms: `propext`, `Classical.choice`, `Quot.sound`. Local module proof verification only; full combined PR CI still required.

## Scope

The compiled index bridge establishes `Fin 292633` ↔ ordered typed row positions (including duplicates, if any). The partition module defines `licensedIndices = univ.filter baseGeometry` and `residualIndices = univ \\ licensedIndices`, proves membership, total partition, and disjointness for all indices.

**Not proved**: the external original NPY bytes equal the Lean data as a theorem; every source row passes the full dynamic gate; original Q3/Q4 dynamic parent/owner/action; all 87 Full87 policies; signed gain; any analytical price or positive budget. **proof_credit only covers the seven local Lean theorems.**
