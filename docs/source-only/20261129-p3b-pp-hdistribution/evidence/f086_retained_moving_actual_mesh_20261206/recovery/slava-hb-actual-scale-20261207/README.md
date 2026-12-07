# S1 actual rough HB and dyadic product scale — 2026-12-07

Scope: existing F039/F041/F042/F043 B dependency cut, b=3/4. Baseline f8562f1127c5e6d24359d01228d7cf58a7807ce1. No changes to source statements, mathematical hypotheses, production proof source or A/C/G19/S2. No attempt to repeat or bypass previously blocked MarkedWholeBoxTensor source transfer.

The remaining WholeCell path has a separate indispensable supplier for P3BAll16ComputedWNumeric: P5ActualHBDyadicProductWindow, whose independent import cut contains six missing modules. The other direct imports RestrictedResidueScale, P5ActualNormalizedPrimeLabelCoefficient, ActualSelectedPairFactorization, Part3ActualWResidualCompletion and ActualSelectedSubproductParameters were already present in the earlier local cache; not rebuilt. Fifteen prior checkpoint objects hash-matched. First two modules are exact existing focused branch overlays, last four exact production files. All six Git blob and SHA256 identities matched the historical grouping-cut source hashes; no adaptations. The first overlay Part3RoughAuxiliarySW is only two rough slot definitions plus two norm bounds, not the entire auxiliary SW estimate.

## Compile, axioms and kernel

Slava task 978487f060fc429f9efbd795ddbd6861 exit 0, Lean 4.33.0-rc1, pinned base Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Focused lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/<module>.olean -i <round>/lib/ImbalancedChen/<module>.ilean <source>, strict owned declaration audit lean -j1 -DwarningAsError=true, independent leanchecker --verbose. All gates exit 0; allowed foundations only propext, Classical.choice, Quot.sound. One unused-variable lint warning in character lift; no source changes for lint.

| Module | Compile s | Audit s | Kernel s | Owned declarations |
|---|---:|---:|---:|---:|
| Part3RoughAuxiliarySW | 3.58 | 3.75 | 4.60 | 4 |
| Part3RoughSlotCharacterLift | 3.29 | 4.07 | 4.42 | 14 |
| P5ActualRoughHeathBrownWords | 4.86 | 3.95 | 4.50 | 75 |
| P5HBRightClosedDyadicRoles | 3.73 | 4.00 | 4.54 | 58 |
| P5ActualHBDyadicOccurrenceFamily | 3.84 | 4.36 | 4.49 | 40 |
| P5ActualHBDyadicProductWindow | 3.54 | 3.88 | 4.43 | 20 |

Total 211 owned declarations audited. No new mathematical declarations.

## Real declaration roots

Task 9115dfbcf7b54e228b30d450396ecdcc exit 0.
- actual_dyadic_rough_HB_identity: 18331 visited refs, 3658 type refs, 18190 value refs, unresolved []. Value ancestors include actual_rough_order_three_identity, actual_term_decomposition, owner_owns, roughOneSlot_eq_coprime_indicator.
- actual_block_six_slot_window: 16741 visited refs, 3460 type refs, 16609 value refs, unresolved []. Actual value ancestors include actual_block_product_window, active_coefficient_tuple, roughOneSlot_eq_coprime_indicator. This proof does NOT use actual_rough_order_three_identity or actual_term_decomposition.
- Both roots retain only approved foundation axioms; full P2 owner and historical FirstExit reindex absent from imports. Type/value sets overlap.
- The exact root identity has 0<=z, 0<=y, n<=y^3, real von Mangoldt with rough mask, signed binomial sum over j in range 3 and actual owned block coefficients. The window theorem preserves nonzero coefficient hypothesis, at most six factors, and product lower <= n <= 64*product lower. It does not claim an arbitrary block is active or supply the uniform analytic estimate.
- F042 existing local supplier restored; no duplicate credit or change to the original global formula ledger. S1 newly closed F formulas: 0; original newly closed F formulas: 0; finite numerical coverage: 0.

## Actual incremental cache and recovery

ARCHIVE /workspace/line-b-w627-20261206/b-w627-hb-actual-scale-20261207.zip 540789 f3ec7073e6e076c151230d700ddf0ac8b77fae67a6a0b7bea4b133e559681fd6
RESTORE_HASH_PASS 44
MODULE ImbalancedChen.Part3RoughAuxiliarySW 708b1a8f87c3840248b52fe94220973f42cc8823 c0d564fee2d8b89341bf1f0ccc6a2baa88f807158b91f9e372691b5a37f26f71 f397245ca786bc19444b9fbc210bf51945fbf92e2fc9b1f0e61246ec9a3c776f a46fc2a9308d05d67efa90e292ed8cdb256176f195f783d549d01f2657196cda
MODULE ImbalancedChen.Part3RoughSlotCharacterLift 2610f692eab7da758e1ea2554d54b0a5714740e1 e18bcb35d3c4693be8607a25676079dfe8db6968d81fac6e78f2deebde854a18 10e537b4bd272ba4508a0a4eef79d8aa1c0e6384bf5ec857bcf2c211f3a079cc 34b02e28b0a1192e2b8bf0f44fdc65b499d0595e82d2b51d6c91b0f5de69c298
MODULE ImbalancedChen.P5ActualRoughHeathBrownWords 6ba7add390bbb457567ab4aba8b52f5bfc050324 103424a6bcab29150c4d2dcb6e552bd845fc13ab675afb0eef57d15be529986b 6b9a937e5957c465b1224e816305a3dfbf0de2c0a0cc73224d86f6f23c7c530d 5112b7dc13844ba7c5950396ee3f41866d08ea2156616649078f9540393d9b9a
MODULE ImbalancedChen.P5HBRightClosedDyadicRoles d2f38f21b8e1985910a8b0705fbd656b1af9caa5 c33e420c3c89fe08ce064049f304ca1ee8bf274eb4795546f58cf8c02f0a5e04 0b554c5fa23f1245400da98b1ac08136851d1edd6c234cb7ea7c01e310c31968 9a5a6592ce1923ba9a1e43a0d0a9ebf91fbdecc1912db0db19e23f749709d479
MODULE ImbalancedChen.P5ActualHBDyadicOccurrenceFamily cec18f3292918b35f10b916b87330fbed93d6d0b abf7e335854137dd6480597dbfe057ca4b1e93f17095574ad57613c02e4db14a dd1745d6d91799477e83fd6083bfd96e4b8007a122ae370d988e69402bad60a2 863221ccc5178333048a8afc558efd790079b5eb1d1154cd766c2293509e5ce2
MODULE ImbalancedChen.P5ActualHBDyadicProductWindow 769b14a577c492d0662c295847013c1d46aeb27f abaee44dedd62ebad8c571169897440b311ba5ca3b101e15018250425eba953f 8b518cbf7e678df3be54c28413fc19fcc33e1862a6fe6e8a3eb37e9f84915fd3 b39f42fe07567a487ea60af0a914a9b6bf612ea73b1b2caf793046941ae95664
RESTORE_IMPORT_AND_DAG_PASS
19b19d451247c766b814c0c1a002e0c4000d38f8ffa17b7fb939fbbfaf106161  /workspace/line-b-w627-20261206/hb-actual-scale-20261207/log/AuditHBActualRoots.log
19b19d451247c766b814c0c1a002e0c4000d38f8ffa17b7fb939fbbfaf106161  /workspace/line-b-w627-20261206/restore-hb-actual-scale-20261207/restore-check.log
5e60683e86e0147f699f606c86b111c32dd8e5f7607ae7d263d4093fc31fab91  /workspace/line-b-w627-20261206/restore-hb-actual-scale-20261207/checkpoint-manifest.json


The archive includes actual olean/ilean, six exact sources, audit/replay logs and manifest. Requires unchanged previous restore-distribution-targets-20261207 archive SHA256 198500b2d883d2a5d3f99d6489eb02fdd1bd3cca2675843d3c035783df9f9d5c and preceding base/Mathlib. 44 manifested files verified; isolated restore import and DAG output byte-identical. Not a standalone full W627 build. GitHub Release binary upload unavailable through connector; actual archive remains in Slava workspace, not a remote binary backup.

## Remaining terminal cut

The six HB imports are no longer missing in this local cut. WholeCell still needs MarkedWholeBoxTensor, WholeCellGeometry and WholeCellPP, then computed grouping and W endpoints, W numeric/selected endpoints, moving grouping and actual signed PP. Existing F041 ClassicalInputs terminal prior evidence at f041_classical_medium_20261203 covers 345 modules and explicitly assumes the same actual spectral inputs; the local restored cache does not contain that terminal object, and the P2 system_info probe returns 429. Do not rebuild the 345-module verified chain merely to inflate local progress. True spectral applicability and complete signed PP remain open. No new proof branch or altered target. Reference attachment unavailable; frozen source and branch DAG used.