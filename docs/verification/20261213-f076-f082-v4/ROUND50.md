# Round 50 — actual envelope sums and disjoint grid union

Original V4 F076.mass.domain/F076.2 scope; frozen manuscript b09e5791235ea2249ebc100db9d728251b276efa. No changed source data or original masks.

EnvelopeMass initial task 94fe8d765f1640c6b491337219dfc236 failed only filtered Finset.mul_sum scalar argument. Corrected commit 90dd651712727680b6643e17e1bdde9beba7917b; strict task a179ea57f6cc4b60b111bf9e41167e13 exit 0. Source SHA256 87d19fabb77c8d38ad357bab2fa6dee008620ae0b7910d1a2811670bf914e753 / object 0b8ef8d89c840b3756307fd053afc1ccb7208c4dac7efb8508b7facc4a8d358a. All three declarations weighted_box_sandwich, grid_sandwich, grid_gap printed only standard axioms. Actual finite weighted tuple sums bounded by constant envelope times rectangle mass, and total gap split into oscillation times total mass plus full coefficient cap times bad cell mass.

GridUnion source commit 26adf7256560f8f9ad6b54ec0aeca809167c1125. Task 2da1a17792fb45aebd79ce39e2b0b6eb proved boxes_disjoint, grid_sum_eq_union, unresolved_point with standard axioms but entire module failed on explicit positivity in bad_mass_le_strips. Repaired commit c32a12b7fc9b61442d60b57703ceb9cd7d63f4c8 using actual hpos tupleWeight; task 8fe1abbbb3154555ab85ede4051ff01f latest state failed. Actual output:

ImbalancedChen/F076V4GridUnion.lean:115:20: error: typeclass instance problem is stuck
  Preorder ?m.438

Note: Lean will not try to resolve this typeclass instance problem because the type argument to `Preorder` is a metavariable. This argument must be fully determined before Lean will try to resolve the typeclass.

Hint: Adding type annotations and supplying implicit arguments to functions can give Lean more information for typeclass resolution. For example, if you have a variable `x` that you intend to be a `Nat`, but Lean reports it as having an unresolved type like `?m`, replacing `x` with `(x : Nat)` can get typeclass resolution un-stuck.
'ImbalancedChen.F076V4GridUnion.boxes_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.F076V4GridUnion.grid_sum_eq_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.F076V4GridUnion.unresolved_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.F076V4GridUnion.bad_mass_le_strips' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]


The GridUnion candidate establishes disjointness of literal ordered tuple sets of different cells, equality of sum over cells with sum over their union for arbitrary tuple weight, and bad mass <= sum of actual nonconstant affine wall strip masses over the same grid tuple carrier. Each bad ordered tuple counted once on left; right may overcount between walls. Constant and identically zero walls are not charged. The next step is actual coordinate-fibre decomposition of each wall strip and uniform product outer mass control using checked wall_absolute, plus continuous counterpart. This is not yet a proof of o(1) for total bad mass or of original manuscript coefficient/label identification. No formula promotion.

F082 run 49084331257/job 150986194311 observed in_progress, last confirmed through070 = 70/154. No new trajectory acceptance inferred absent successful final job and artifact. F078 historical objects remain unrecovered. No independent serialized replay or numerical regeneration.

## Final same-round strict acceptance
Task 4b62cdf00c0442a284738c64df4a8c71 failed on inferred indicator type. Final source commit a104ca480a9a7fa3180581d52574ef1c659bc2ab supplies explicit real-valued indicator nonnegativity before Finset.single_le_sum. Task 5f06c82256de4445814ffe8827433818 completed exit 0 under warningAsError=true, autoImplicit=false. GridUnion all four declarations strict PASS; printed axioms only propext, Classical.choice, Quot.sound. Source SHA256 ff4cc40165b41448572127a53a4f2e6ce8360735e95911806032b751603b9742 / object 64c01587b6563b559338fd16402c9a6c2098a7b0603fa7b8d84a678374913ff4. Total round 50 new strict local declarations 7 (EnvelopeMass 3 + GridUnion 4). Whole F076 still open; quantitative wall-fibre mass and actual manuscript label/integral binding remain.
