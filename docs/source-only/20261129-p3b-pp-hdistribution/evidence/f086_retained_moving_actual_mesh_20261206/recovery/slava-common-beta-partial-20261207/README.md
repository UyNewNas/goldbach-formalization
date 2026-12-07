# S1 common-beta partial continuation — 2026-12-07

B baseline 47cfe755ba27e5a5da9a0794e2fd0f66018757b9; original historical C donor commit 16a367181195e5d27e4523c67d3cb7675c055286. Scope strictly existing F043/F086, b=3/4. No new statements or hypotheses. Seven previously verified objects reused by hash from the previous archive. The historical adapted source hashes differ from the raw donor and the newly checked minimal adaptations; this is a distinct isolated candidate build, not verification of those historical adapted bytes or full production W627.

## Acceptance

| Module | Compile s | Axiom audit s | Independent replay s | Owned declarations |
|---|---:|---:|---:|---:|
| P5OriginalOrdinaryPresievedDensityComparison | 5.27 | 3.98 | 4.76 | 8 |
| P5ZU1011OriginalSixteenCommonSmallParameters | 6.28 | 4.57 | 5.18 | 34 |

All successful gates exit 0. Lean 4.33.0-rc1; lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/<module>.olean -i <round>/lib/ImbalancedChen/<module>.ilean <source>, strict owned declaration audit via lean -j1 -DwarningAsError=true, independent leanchecker --verbose. Tasks 7f6b9538cc3247ab88e12a1c58c2cb82, 90ddc4968ef7471b83f91b687eaf7336 (latter task subsequently stopped on W16, but first module's three gates completed). Only propext, Classical.choice, Quot.sound.

Actual root audit (task 2f9683031c48494a848511e9a724c797, exit 0):
* exists_same_presieved_sigma_density_comparison: 67452 visited refs, 10859 type refs, 66968 value refs, unresolved []; proof-value edges include physical_density_eq_rows, exists_common_beta_ordinary_density_comparison, exact_pushforward.
* actual_selected_common_bounds: 32611 visited refs, 6150 type refs, 32336 value refs, unresolved []; proof-value edges include owner_mem_selected, kappaMax_le_cell, ellMax_le_cell.
* Both roots only approved axioms. Full P2 owner and historical FirstExit reindex absent. Counts overlap; do not sum type and value refs.

## Exact minimal patch (proof bodies only)

Apply to donor sources at 16a367181195e5d27e4523c67d3cb7675c055286; raw blob f1623e31010669f63caca2ec7e83bb3ddbbcdf7d (density), 36e10673443ad6393d1cb063568bf581c6aa3c26 (parameters).

```diff
--- a/ImbalancedChen/P5OriginalOrdinaryPresievedDensityComparison.lean
+++ b/ImbalancedChen/P5OriginalOrdinaryPresievedDensityComparison.lean
@@ -50,1 +50,1 @@
-    simpa only [slots,Matrix.cons_val_three] using hlegal.2.2.1
+    simpa [slots] using hlegal.2.2.1
@@ -68,1 +68,1 @@
-      simpa only [physicalDensitySum,one_div,div_eq_mul_inv] using hpush.symm
+      simpa only [physicalDensitySum,one_div,div_eq_mul_inv,one_mul] using hpush.symm
@@ -115,1 +115,1 @@
-  dsimp only at herror ⊢
+  try dsimp only at herror ⊢
--- a/ImbalancedChen/P5ZU1011OriginalSixteenCommonSmallParameters.lean
+++ b/ImbalancedChen/P5ZU1011OriginalSixteenCommonSmallParameters.lean
@@ -108,3 +108,6 @@
-    apply Finset.eq_empty_iff_forall_not_mem.mpr
-    intro j hj
-    exact (mem_selectedCells j).mp hj (hf j)
+    ext j
+    constructor
+    · intro hj
+      exact False.elim ((mem_selectedCells j).mp hj (hf j))
+    · intro hj
+      exact False.elim (by simpa using hj)
@@ -128,1 +131,5 @@
-  have heighth : (kappaMax n:ℝ)≤(1/8:ℝ) := by exact_mod_cast kappaMax_le_eighth n
+  have heighth : (kappaMax n:ℝ)≤(1/8:ℝ) := by
+    have h : ((kappaMax n : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) :=
+      Rat.cast_le.mpr (kappaMax_le_eighth n)
+    norm_num at h
+    exact h
```

## Actual incremental archive

/workspace/line-b-w627-20261206/b-w627-common-beta-partial-20261207.zip — 285867 bytes.
SHA256 16dc9e5952b3519a39362fe052f277d9e50ff5fa6ef8b9a5c6fb325f808f2cc2.
Manifest SHA256 a422e0bec227573a3e083ccca59cd3392547b9ac7e9770d3dc71d0f4fe16fd84.
Two modules, actual olean and ilean, verified patches, audit/replay logs, failed W16 source/logs separately identified as BLOCKED, not accepted.

| Module | Adapted source SHA256 | olean SHA256 | ilean SHA256 |
|---|---|---|---|
| P5OriginalOrdinaryPresievedDensityComparison | a19ba31a804b6c2e97bb19b2e9f9c15846b96827d2ca9142202916aabebb5df0 | 440737f64965114a0a3264c8cd4d437bb2a909d226e25e4572e72b74d0ef78f5 | a9fbe3bf16cb605c80d84198d44d9a3679fa8c1870cbeba58f2706a544fead67 |
| P5ZU1011OriginalSixteenCommonSmallParameters | 621ea171252c6c32d441a786945d6244982b4212a6664c77880348d2f450f704 | d1aea847aa1df5a0552bcbc18865b3fe63a5c4bb911d17024d4380276bfd3717 | 1e328ae8a67fcaec7204a4baed0c34de955183cf387c9e956695382127daa2c6 |

27 manifested member hashes checked. Restore to restore-common-beta-partial-20261207 and overlay unchanged previous restore-presieved-joint-20261207 plus pinned affine base. Root audit and restored audit log hashes identical: 3ea6da2d1ca387b7cfda06e0a1d6fdbe7c686eac3225ac3f184c6dd6ad9dde32. RESTORE_IMPORT_AND_DAG_PASS. Requires matching previous archive 446d5b396db8f40d46996de4eab9d1d13dab2b9cfbf0f4bd156f236e8ba5358f, base and Mathlib. Release binary upload unavailable through connector; actual archive retained in Slava workspace. This record is not a remote binary backup.

## Remaining cut

P5ZU1011OriginalW16JointFactors: three bounded attempts, final failure at lines 97 and 102: proof hprod/hpos are on complete ... while expected is U1011OriginalW16NearCapFactors.completedBins ... . Exact next action: unfold the existing underlying completedBins declaration (not only the local abbrev), using the already compiled near-cap factor proof; verify identity in current environment. Do not add stronger factorization hypotheses or new declarations. Candidate and prior failures preserved separately in archive. No W16 object accepted. Subsequent necessary consumers P5ZU1011OriginalW16JointSmallBeta -> P5ZU1011OriginalSixteenNearCapCommonSmallParameters -> P5OriginalCommonBetaActualParameters -> P5OriginalJointCommonBetaModel -> WholeCellGeometry/PP and W endpoint grouping. Actual analytic signed PP and full owner migration remain open.

Two verified local suppliers, 42 owned declarations audited, no new frozen formulas or S1 terminal closure, no new numerical coverage, no new mathematical declarations. No A/C/G19/S2 modifications. Skill reference attachment unavailable; frozen lock and actual source govern. Historical adapted hash difference means no claim of production source identity; no production module edits in this evidence commit.
