# P1.4 opaque indexed owner — local Lean receipt (2026-11-29)

- **Repository:** UyNewNas/goldbach-formalization, Draft PR #20, working branch `audit/p1a-index-bridge-20261129`.
- **Source base:** `chatgpt/p1-4-rawbox-acceptance-20261125` (keep original archive and earlier proof files unchanged).
- **Lean/toolchain:** 4.33.0-rc1; pinned Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
- **Module 1:** `P1OpaqueRowBoundary` provides `@[irreducible] def sourceRow` and kernel-proved `sourceRow_eq : sourceRow i = archiveRow i`; the row is not an invented replacement bank.
- **Module 2:** `P1AdoptedOwnerMaskedIndex`, using the existing original `adoptedOwners_original_decoded`, `decodeFifthRows_selected_eq`, `adoptedOwners_firstStop_zero`, and `adoptedOwners_firstStop_buffer`.
- **Result 1:** `adopted_owner_retains_original_mask`: an adopted owner from the same typed source row has a decoded witness with exact original `maskSlots`.
- **Result 2:** `adopted_owner_mask_and_firstStop`: the SAME decoded witness preserves the original mask and satisfies both original first-stop predicates at `0` and `e`.
- **Local proof checks:** `lean` compiled both modules and emitted corresponding `.olean`, `leanchecker` replayed both, and fresh imports with `#check`/`#print axioms` succeeded. Axioms subset: `propext`, `Classical.choice`, `Quot.sound`.
- **Evidence SHA256:** boundary source `8595c9a66f1c8e2dad25d0a4b35e17739eb3fbb9b7b16a7db97c50c8954768b0`; boundary olean `f206fa63edd72295c2aeb14e022970a134d170880540c32e9e5a4bd156da7dcd`; owner source `7ee2b80691e5e9ef19e71622f52ffb6b38156877b7378880eab40f66b6d581b5`; owner olean `c964a27725060f6ab0b0eb7006147f20fdbcfefd63dfc4a538e7a9e510f5c4f2`.
- **Security/semantics:** `sourceRow` is definitionally tied to `archiveRow` by proven equality, not by any axiom. No `sorry`, `admit`, `native_decide`, `unsafe` or new axiom.
- **NOT proved:** raw `.npy` byte equality by Lean; entire Full87 dynamic owner/action, the two complete `gateCheck` tests, original historic Q3/Q4 identity or signed saving/reserve. The local receipt is not full PR CI or P1.4 closure.
