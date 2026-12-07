# S1 original joint presieve continuation — 2026-12-07

Scope: existing F043/F086 suppliers only, b=3/4; no Lean source changes, new mathematical claims, new assumptions or expansion. Exact source pin: 28e2a932222a486d72557fed54166e79e9015392 (codex/line-b-m001-actual-s1-20261201). Frozen formula lock blob 58f5cad3f9285cd1b42a6d73b671b435b0ba8af6. Original ordinary presieve and joint count upper bound, retaining actual source partition and same presieved sigma for density/AP/centre.

## Actual compilation and independent replay

Slava isolated compile task 712906dd24c248a7a1cc9ecac0f6ddce, exit 0. Lean 4.33.0-rc1. Directly compiled original files with lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/<module>.olean -i <round>/lib/ImbalancedChen/<module>.ilean <source>; strict audit with lean -j1 -DwarningAsError=true; independent leanchecker --verbose ImbalancedChen.<module>. Previous four verified objects reused (68 owned declarations audited in preceding round), not counted again.

| New module | Compile s | Kernel replay s | Owned declarations |
|---|---:|---:|---:|
| P5OriginalOrdinaryPresievedSigma | 14.05 | 4.93 | 16 |
| P5OriginalOrdinaryPresievedQuotientUpper | 4.72 | 4.77 | 7 |
| P5OriginalJointPresievedCompiler | 4.10 | 5.00 | 14 |

All 37 owned declarations passed transitive axiom audit; only propext, Classical.choice, Quot.sound. All three replayed independently.

## Actual type/value closure

Root: ImbalancedChen.P5Z.OriginalJointPresievedCompiler.original_joint_source_upper.
34659 distinct visited references, 6474 distinct type references, 34378 distinct value references, unresolved []. The type/value sets overlap; their sizes must not be summed. Proof-value edges include joint_row_upper and joint_exact_pushforward. The three ordinary lemmas original_same_presieved_sigma_upper, exact_pushforward and ordinary_same_sigma_presieved_difference are **not** in the audited root's type/value closure; do not count them as mandatory proof-value ancestors. Auxiliary joint_exact_pushforward: 32998 visited references, 6189 type refs, 32720 value refs, unresolved []. Both roots pass axiom restrictions. Full P2 owner and historical FirstExit reindex absent from imports.

The root is a local count upper bound with explicit parameter hypotheses (1<N, eta>0, 1<B, w<=B, w<=Z on the ordinary tuple rows). It preserves fallback, density, signed AP and signed centre terms. This is not the F043 analytic signed PP estimate or the completed F086 11-term consumer.

## Seven-object incremental cache

Archive: /workspace/line-b-w627-20261206/b-w627-presieved-joint-20261207.zip
Bytes: 561642
SHA256: 446d5b396db8f40d46996de4eab9d1d13dab2b9cfbf0f4bd156f236e8ba5358f
Manifest SHA256: d5924bed12a4325eac4622e23b08f68812f528cf3151044c5a68f9cd49d0f97a
Root audit and restored root audit log SHA256 (identical): 8689b2aab6d6ff35ca0ba99ea23f57d6e5b07a4c8047c720bbf89b8402c6d339

| Module | Source Git blob | olean SHA256 | ilean SHA256 |
|---|---|---|---|
| P5OriginalOrdinaryBetaRegroup | 1ff2e1852877689470a0f06c8a30dbca4d30a0ae | a795837fec6e8e064f722a5793f932610870779b7029c00f8548c6d5ba62d15d | 28b01424860264f33481e0ec15f1b1c0d613d3c42c97433fc83f1e8dbfa0c6f5 |
| P5OriginalOrdinaryConditionalPrefix | 4db23879fbf392a971087f59a865e9af24741a38 | 5e061ecb9af08db7addd355fb6cce38d23dd49c04f36b730b964a195a2bd10af | 95f2251aadd825ce9c226d39a3bc27499358ab714451ce9fba2cf0cee35704e9 |
| P5OriginalOrdinaryResidualArithmeticFactor | 3b1e592361384b5b439bab0872387b2d3e7726f9 | 159a37bedaab2f368b7acf31e265ea50e2b09a8030647162c9df3b8a312a4d09 | b656dd4b133c9728ecf55f78f05327bea3206612f70cd7f1a0cbe1f66cfd0ce6 |
| P5OriginalOrdinaryCommonBetaModel | 062a935a81b24f3a5c92cebc38147c2057f5d6a6 | 5672c1504c9bf6bd2a8311faaefe58f1126ac0dbd5ca37c47a0d9ea3587fb73c | 1fd715735661bed96554522e48437f7dd75cbb3e2aff524653678f30b5ca682e |
| P5OriginalOrdinaryPresievedSigma | db5f25aefb131789643cca8989cf5f6a7d8fe8a9 | d44f081bab8e2b9a9f452ac1cb5cb3704e9adf439d5d3f8d74be6f143b586f62 | 2732b818b3625221a26259c47710e8b4b6bd6b7a47e0307ed0f13fc84c33bc67 |
| P5OriginalOrdinaryPresievedQuotientUpper | 1658e8939479582bc3c0cf74f92ba93ccb140e45 | 0233242a9001321552419fbb7bf75f86b7daba7a68f4f39013ffb416f677ec40 | d589ec8ace77a04baa40cc69218edce6cfacb3728d7f4b79a315306a3a359d00 |
| P5OriginalJointPresievedCompiler | 33d6ed92c8b17a916a8bd5da97622cc6ce6f7f59 | 317bfd5806b63d3e6430f6731f174f7bb29ae3dd801dc03d6707f7f3b95a8ec0 | 4106c185890657c1ee15852da2c5ffebe64ffdd639fe1d22ae6ac9f2d1172c9e |

Recovery task b1d456505b254b848532280428d873b3 exit 0. ZIP integrity and 53 manifested file SHA256 checks passed. Extracted into restore-presieved-joint-20261207; used archived lib as first LEAN_PATH entry plus unchanged affine-cut-20261206 base, without the two original build roots. Restored strict root audit reproduced identical log SHA256, RESTORE_IMPORT_AND_DAG_PASS. Incremental archive requires matching base and Mathlib, not standalone. Actual ZIP remains in Slava workspace; Release upload unavailable through current connector. This commit is evidence, not a remote binary backup.

## Remaining exact cut

P5OriginalOrdinaryPresievedDensityComparison (requires existing ActualFirstExitDensityProjection and accepted P5OriginalCommonBetaVariableCutoffReserve) → P5OriginalCommonBetaActualParameters → P5OriginalJointCommonBetaModel → P3BAll16WholeCellGeometry / P3BAll16WholeCellPP → existing W endpoint/group consumers → actual signed PP. Reuse already accepted suppliers wherever hash compatible. Separate outstanding owner migration and true analytic spectral applicability. No new F formula closed; F043/F086, hUpper, hLower remain open. Do not relabel this isolated verification as full production W627 coverage. A/C/G19/S2 not modified.

Plugin reference attachment reuse-first-cost-calibration.md was not retrievable; actual frozen short lock and branch source were used. One auxiliary shell inspection initially used python (missing) and was rerun with python3; no effect on verified artifacts.
