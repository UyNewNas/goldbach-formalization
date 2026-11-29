# dev-short: first proven-source import closure (2026-11-29)

## Version and evidence
- External source: `goldbach-formalization/dev@477b2a329d47e33a0e38a986e229fecb5cbf68fc`.
- Compiled receipt: `dev@878197d4126c0ff05827ac911678cdd610334f5b`, `docs/dev/VALIDATION_20261129.md` — `P5OriginalElevenEventualAssembly` 28 cached matching modules + 6 source elaborated; `P6ActualP4BP5Endpoint` 71 cached matching modules + 10 source elaborated, exit 0; `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- Exact dev comparison `878197d..477b2a` changes **documentation only**; matching compiled source remains unchanged.
- Static `ImbalancedChen.P6ActualP4BP5Endpoint` import closure = **81 Lean modules**. No module not in this closure is imported; external pinned Mathlib + goldbach-lean dependencies are via the original Lake manifest.
- **Important:** imported source modules are not individually rebuilt in this branch until the isolated clean build is recorded. The prior receipt reused pinned matching .olean files for some imports. Two files carry old SOURCE_ONLY header comments; for these, the compiled statement and actual theorem parameters, rather than header comments alone, are authoritative.

## Exact formula coverage and limits
| Formula family | Imported source role | What is actually established |
|---|---|---|
| F001–F010 / F104–F108 | `CurrentMainTheorem`, `CurrentNumericalTransfer`, `OrderedBad`, `SingularSeries` | Finite definitions, count transfer, conditional main theorem, numerical transfer only; **hLower/hUpper not supplied** |
| F052–F069 | `CurrentChenPointwise`, `CurrentChenPairedDeletion`, `CurrentChenMeanLedger` | Combinatorial/finite weights and conditional mean ledger; actual 11 analytic estimates not supplied |
| F084–F092 / F100–F102 | `P5OriginalElevenEventualAssembly`, `CurrentChenLowerScale` | The P5 **conditional** signed mean reduction; joint U10+U11 supplier option present, real 1106 numeric/analytic proofs still open |
| F044–F051 | `P4BActualOuterUpperAssembly`, `ActualUpperCountingInputs` | Conditional geometric outer majorant and count assembly; genuine P1 density + P3 signed distribution not supplied |
| F011–F037, F038–F043, F093–F099 | Not imported in this first batch | P1 Full87, P3 medium/PP, P2 total certificate require separate source/kernel validation and precise downstream consumers |

**Unclosed requirements**: actual `hdensity`, actual uniform signed `hUniformPP`, P5 actual `h₁...h₁₁` (or joint U10+U11), `hCoefficient`, and any remaining P4 geometry and error budgets. None may be discharged by assumption disguised as a completed proof. The final theorem is NOT closed.

## Full immutable source manifest
| External module path | Git blob SHA |
|---|---|
| `ImbalancedChen/ActualFirstExitDensityProjection.lean` | `b065ab1afb8470ad4df3924373353ee6b2b472a8` |
| `ImbalancedChen/ActualNormalizedRhoError.lean` | `21d83c3f1b40bcf70ee43c301ed7054199d2006e` |
| `ImbalancedChen/ActualPrimePresieveSplit.lean` | `b4c93c70c999b64a36cda48cbce22a89446fa5b2` |
| `ImbalancedChen/ActualSieveGate.lean` | `5b911096bc4776d1b4698ca42bc66c65f7cc6a91` |
| `ImbalancedChen/ActualSmallEulerNormalization.lean` | `e381b857ad6f3e1810826a5e62eb3c54547c9527` |
| `ImbalancedChen/ActualSmallRosser.lean` | `7694cfab8b78a5df4a927ed14878935d2b4855f1` |
| `ImbalancedChen/ActualSmallRosserDensity.lean` | `964f2774dc2900a6e6dda0d5f8f833ada2803d4a` |
| `ImbalancedChen/ActualSmallRoughAttachment.lean` | `e240dc345863d3341fb32264ecd57e05a0094603` |
| `ImbalancedChen/ActualUpperCountingInputs.lean` | `c6d7cc0dbf52817c9e949cd50aaf71caaf1fdc98` |
| `ImbalancedChen/ActualUpperDensityAssembly.lean` | `e363dee459e99b2be6f83f2c70b15f8968fd4817` |
| `ImbalancedChen/AsymptoticTransfer.lean` | `bc12cbc4b2f920acc21b18228f9b58922a992957` |
| `ImbalancedChen/BadSourceLocalization.lean` | `361c7d6e012e4dafb093d4b96576e46e37c7bc31` |
| `ImbalancedChen/CenterPrimeTail.lean` | `8402a429e9aac3704e118fe15be2d5a8c179cf71` |
| `ImbalancedChen/ChenInitialPrimeSource.lean` | `c0cd3f4ae975b42159033002b7004810f40a88bc` |
| `ImbalancedChen/ChenQuotientPrimeSource.lean` | `f1c57933b7fcd4f4fff5bdf64a211543982cae2e` |
| `ImbalancedChen/CoprimeRecentering.lean` | `d68ddf716663a58a7ceb6aaf7256b8175395e5d8` |
| `ImbalancedChen/Counting.lean` | `57ae617b09bcdd1016189b3300f4618b0cfc07ef` |
| `ImbalancedChen/CurrentChenLowerScale.lean` | `7f13b7bc1d89bae22b5936aaedce1b39c2fefc30` |
| `ImbalancedChen/CurrentChenMeanLedger.lean` | `59e259fd376660af2a6209b00a68ed83794a3b87` |
| `ImbalancedChen/CurrentChenPairedDeletion.lean` | `3525cd4726a4df3bcd200a445ff04f4f478086fb` |
| `ImbalancedChen/CurrentChenPointwise.lean` | `c7922b587de7b0af31d4be87a6b2c9bd3998e175` |
| `ImbalancedChen/CurrentChenSummedBridge.lean` | `856c2ea470b4f76a230edc2168f4c4dbe6fcb1fb` |
| `ImbalancedChen/CurrentMainTheorem.lean` | `feb9f65c5e0268b93eec458cd0faa5151181aa2d` |
| `ImbalancedChen/CurrentNumericalTransfer.lean` | `f9ca13276bee9f9c734127dd69a87902eeecb258` |
| `ImbalancedChen/CurvedRegionDiscrepancy.lean` | `2e9493cf31feaef3d7d5cd0b17f561491dacb88b` |
| `ImbalancedChen/EnlargedSelbergCap.lean` | `a53e72f435c0839d5c03fd1a3dc67f9fe01d478c` |
| `ImbalancedChen/EulerNormalizationLimit.lean` | `8c5e2379084a5f08feefb18bc4b89aac5068d76d` |
| `ImbalancedChen/FiniteSieveEuler.lean` | `30f20937e4f55d0cde230c577ec78e04466586dd` |
| `ImbalancedChen/FiniteSieveModel.lean` | `3f478da9e7d9039e2b9a8fe3dfae85fd6432082a` |
| `ImbalancedChen/FiniteUpperCarrierCore.lean` | `e51fea407f58c4aff8b02aef4c55a61bf1544878` |
| `ImbalancedChen/FirstExitPresieveProjection.lean` | `7882597397f241daa195ea29e11e2f447c4a8b85` |
| `ImbalancedChen/FirstExitTree.lean` | `f2ba680e0341b9391580d9521e3cdf9effb083b7` |
| `ImbalancedChen/FixedRoughCoefficients.lean` | `9e9790cbc1b4254b083828614f5e9d554dc1a8b7` |
| `ImbalancedChen/HalfProductGeometry.lean` | `8fe2d17180b175d32de0b4ad5177ebc542555e4a` |
| `ImbalancedChen/HalfProductMassError.lean` | `33ccd65a33cccc6598b5b602dd449f589cfbfe38` |
| `ImbalancedChen/HalfProductMassFibres.lean` | `699914fdfa3c7141e66628e25762fa8ff90236fa` |
| `ImbalancedChen/HalfProductMassLimit.lean` | `90863fd5b55300438afacee100e7a1ea656ab94e` |
| `ImbalancedChen/HalfProductMassSplit.lean` | `4d9999984f19562a5b7dcc8545150626279a9919` |
| `ImbalancedChen/HalfProductSource.lean` | `8c467f23aa29f8490c861a51d680a2cf1dfa6fc9` |
| `ImbalancedChen/LogCutoffError.lean` | `86029489e27cb78e09044b75e065a510ce86599e` |
| `ImbalancedChen/MassLogIntegral.lean` | `3749cc191adbb902dbc76ff884e8f8283adb5402` |
| `ImbalancedChen/Multiplicity.lean` | `a72337e02bbd29053795ee0ca80c7e20ce5adc10` |
| `ImbalancedChen/NormalizationGrowth.lean` | `68ae5967ecc28cf5698426f9ec870ce1da5ce254` |
| `ImbalancedChen/NormalizedSmallRosserError.lean` | `39e97a7bc9b5d47ca17758ff40e7d355debe1146` |
| `ImbalancedChen/OrderedBad.lean` | `833dad30f9604b0c184e681f6ea7a1758b3fc65b` |
| `ImbalancedChen/P4BActualOuterUpperAssembly.lean` | `db3b95947dfac6feaec494d072a5928ca02e0689` |
| `ImbalancedChen/P5OriginalElevenEventualAssembly.lean` | `d5639f38d8c3c55b4fce6138ce5a2a1671e10571` |
| `ImbalancedChen/P6ActualP4BP5Endpoint.lean` | `1d543dc83cd59ed01ef6c8ff2f8e44784498ffea` |
| `ImbalancedChen/PhysicalUpperWeightBridge.lean` | `4332be7d759bec16d845568e32ef47b73a058424` |
| `ImbalancedChen/PowerErrorBudget.lean` | `2800f9c8fee478bb06bc4342aa6da853d3afef82` |
| `ImbalancedChen/QuotientChenElevenSum.lean` | `f5ad32f0351104a4ae7f5fdb19c4bdf3b324ff96` |
| `ImbalancedChen/QuotientChenFourCounts.lean` | `016d773d4a2878ac12febb58a54fd54853eeefda` |
| `ImbalancedChen/QuotientChenFourPrime.lean` | `9e28178171894a89410e2c223572bb5bf9e59efe` |
| `ImbalancedChen/QuotientChenInitialCounts.lean` | `604cb8a82ddd6d0b7aad074de4e8f622416f75ad` |
| `ImbalancedChen/QuotientChenNinthSwitch.lean` | `2c1fb260de50ec056a8af20a9bfa6d87f9a70cfa` |
| `ImbalancedChen/QuotientChenPositiveBound.lean` | `71988b67648fcbe079fe44b4b5fc1b54ec1d0c75` |
| `ImbalancedChen/QuotientChenSummedBridge.lean` | `0d4746f37db6b3766d619ac4ee9e3b3b74ffce09` |
| `ImbalancedChen/QuotientChenSwitchGeometry.lean` | `3b0ef7080e16c947d7e33cca8d808dc1abddc6c9` |
| `ImbalancedChen/QuotientChenWeightCases.lean` | `87ee7d72eff004f16da05171d11b1ad63db2846a` |
| `ImbalancedChen/RationalPowers.lean` | `b60d9d8c580b55799634f3ff2df247c1e9523eea` |
| `ImbalancedChen/RealHalfProductMass.lean` | `d3653a2772510f78877b3ce931976de8b8c22676` |
| `ImbalancedChen/RealHalfProductMassSplit.lean` | `b9020ee52495961b2af3acd2dc56541dbe735012` |
| `ImbalancedChen/RealHalfProductMassSuppliers.lean` | `0da97fa2414f1a872a3a7b2df95879037ea3d306` |
| `ImbalancedChen/RealHalfProductSource.lean` | `3b383bb49188c6bf2dc1a44481a1c478d55f1a10` |
| `ImbalancedChen/RealPhysicalUpperWeightBridge.lean` | `f622e42ee16f58494b09783583f0c1148e3f7a3d` |
| `ImbalancedChen/RealUpperCountingAssembly.lean` | `6e6843444cafa0e1d51a903981da0092983d2ac0` |
| `ImbalancedChen/RetainedModuli.lean` | `3bb73709f2470bd8692c4a5ddbdce670e697bd8b` |
| `ImbalancedChen/RosserEndpointBridge.lean` | `7d3fbeac2ebd611486e30585260bbf829df5e5be` |
| `ImbalancedChen/RoughAbsoluteDensity.lean` | `435bd83de29a6d1a47e892fec1ae48cec5918e9f` |
| `ImbalancedChen/RoughPowerParameters.lean` | `680479e7ed4c515f21d215f083debe657bb284bc` |
| `ImbalancedChen/RoughPrimeUniverse.lean` | `83eed818d7e7330ddcf6bcff790a93c884a1263c` |
| `ImbalancedChen/RoughSquareException.lean` | `16dd40557631c9bfc694a8ba3487223d76c45543` |
| `ImbalancedChen/SieveSourceCoprimality.lean` | `a74006208533c186604905a33e935a5252034e29` |
| `ImbalancedChen/SignSensitiveAttachment.lean` | `c08d5dc383ad4f789df32549b89d72c6d86146af` |
| `ImbalancedChen/SingularSeries.lean` | `d7e2d4a957b4647e259378f91e2a8c27c7d095c8` |
| `ImbalancedChen/SmallRosserErrorLimit.lean` | `1344d8f88f30db12381397eec711639378c1760a` |
| `ImbalancedChen/SmallRoughAttachment.lean` | `8eadffec1c24e742bd12906d02be91d2bb5209c4` |
| `ImbalancedChen/SmallRoughDensityError.lean` | `1765ebb92497277a04c8a185b63b611821023f2d` |
| `ImbalancedChen/SmallRoughMainTerm.lean` | `dbdededd1e3d8f3f7cea9018d625d68a3ad824b2` |
| `ImbalancedChen/UniformPrimeTail.lean` | `2e35378c300cabea81e0f1f692a6e5fe97235fd4` |
| `ImbalancedChen/UpperCoefficientPerturbation.lean` | `7b024033e58e19c0dcf94de322d6cb7d6815d987` |

## Second incremental import — P3 E1
The additional 29 source blobs are listed in [P3_E1_IMPORT.md](P3_E1_IMPORT.md). They are compiled E1 local inputs, **not** the complete signed PP estimate. Import remains bounded to 110 existing modules and one thin root.
