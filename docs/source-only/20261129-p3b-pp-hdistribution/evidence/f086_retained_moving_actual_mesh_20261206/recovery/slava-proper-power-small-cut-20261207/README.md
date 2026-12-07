# S1 original dyadic partition and proper-power divisor provider cut — 2026-12-07

Scope: existing F041/F043 / proper-power/SmallTrim dependency cut, b=3/4. B baseline dfe6b8df849ec54e9cadb01af5fc61619c4ef295. Reuse original production statements; no mathematical declaration, hypothesis, or source edit, no new formula closure, production installation or A/C/G19/S2 changes. All 39 prior checkpoint module object hashes matched. No calls to retired P2 worker.

## Exact supplier recovery

Task dcbaa447998b430bb3188d59089c07fc exit 0. Lean 4.33.0-rc1, pinned existing Mathlib. Seven original sources match the pinned B Git blob; read-only donor copies from local worktrees. Focused lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/<module>.olean -i <round>/lib/ImbalancedChen/<module>.ilean <source>, owned declaration audit lean -j1 -DwarningAsError=true, independent leanchecker --verbose. All per-module gates exit 0.

| Module | Compile s | Audit s | Kernel s | Owned declarations |
|---|---:|---:|---:|---:|
| Part3OriginalDyadicChartPartition | 4.28 | 4.25 | 4.77 | 13 |
| Part3ComplexDispersion | 5.41 | 3.96 | 4.66 | 30 |
| Part3CommonSmoothCutoff | 5.29 | 4.16 | 4.54 | 46 |
| Part3FactorFiberDivisor | 4.54 | 13.74 | 5.25 | 30 |
| Part3ComplexCRTConsumer | 5.36 | 3.80 | 5.31 | 25 |
| Part3CleanBetaLargeGCDMajorant | 5.47 | 4.29 | 4.47 | 26 |
| Part3PolynomialResidueDivisorBound | 6.15 | 3.99 | 4.25 | 14 |

184 owned declarations audited; allowed foundations only. This is verification/reuse, not 184 new mathematical declarations. Original dyadic partition retains the exact weighted prime-product discrepancy. Existing divisor subpower bound is actually called in Part3ProperPowerLogSaving.divisor_power_subpower, while the polynomial-residue estimate retains the exceptional term and explicit MediumAdmissible premise. No claim of complete F041/F043, no numerical coverage.

## Dependency and restoration evidence

Initial named audit 6ab74ace5b034f899ed5e178287517a5 failed solely on two incorrect namespace qualifications in the audit script; corrected those names, no mathematical source edits or module recompilation. Successful task 364ed757645f47b3a58a17f267588102 exit 0.

```text
Full P2 owner imported: false; historical FirstExit reindex imported: false
ROOT ImbalancedChen.Part3.primeProductSignedError_eq_sum_originalDyadicCharts; refs 8633; type refs 1896; value refs 8540; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.Part3.originalDyadicChartWeight_sum_eq_one; type false; value true
REFERENCE ImbalancedChen.Part3.PolynomialResidueDivisorBound.eventually_fouvryTau_le_rpow; type false; value false
REFERENCE ImbalancedChen.Part3.MediumAtom.commonLargeBetaGCDW_norm_le_majorant_add_exception; type false; value false
REFERENCE ImbalancedChen.Part3.commonLargeBetaGCDDivisorMajorant_subpower; type false; value false
ROOT ImbalancedChen.Part3.PolynomialResidueDivisorBound.fouvryTau_le_const_rpow; refs 41895; type refs 7381; value refs 41536; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.Part3.originalDyadicChartWeight_sum_eq_one; type false; value false
REFERENCE ImbalancedChen.Part3.PolynomialResidueDivisorBound.eventually_fouvryTau_le_rpow; type false; value true
REFERENCE ImbalancedChen.Part3.MediumAtom.commonLargeBetaGCDW_norm_le_majorant_add_exception; type false; value false
REFERENCE ImbalancedChen.Part3.commonLargeBetaGCDDivisorMajorant_subpower; type false; value false
ROOT ImbalancedChen.Part3.commonLargeBetaGCDW_polynomial_residue_raw_bound; refs 47702; type refs 8389; value refs 47312; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
REFERENCE ImbalancedChen.Part3.originalDyadicChartWeight_sum_eq_one; type false; value false
REFERENCE ImbalancedChen.Part3.PolynomialResidueDivisorBound.eventually_fouvryTau_le_rpow; type false; value true
REFERENCE ImbalancedChen.Part3.MediumAtom.commonLargeBetaGCDW_norm_le_majorant_add_exception; type false; value true
REFERENCE ImbalancedChen.Part3.commonLargeBetaGCDDivisorMajorant_subpower; type false; value true
ARCHIVE /workspace/line-b-w627-20261206/b-w627-proper-power-small-cut-20261207.zip 1264970 69f747ea80eb8dc347440dc1ce7365c389f4c6e0bdff0d449bb88d32de481e49
RESTORE_HASH_PASS 52
MODULE ImbalancedChen.Part3OriginalDyadicChartPartition b3e056309caf4cd11def7d7fc98b58bc273a9cbd 00e291af673418e7c87bc0faa363eb5602efef6b7ed7a3d587875f0806628938 e35d6c6c58689f20aa172ebaf3364a78ef6d627cc0a89de4bc30179527095947 fb27a9d8283a0f833582ff274cf276c3f9e49924653b207328f081b7ffa66639
MODULE ImbalancedChen.Part3ComplexDispersion 62f3e6b26329dcf849cbf7d2a25f976ca119a958 edb3249a3e84576148d7e1ff881debb5467005d1cac772d33505320a14d6c7c4 790116ecc24a95a794ffeebd9b76596fc22a663f8540871aa2523eaf40b9be37 4fb413c9fa404a7c9caac9e6bf43737c55868b538cefc52fdd161fb36d6e9d89
MODULE ImbalancedChen.Part3CommonSmoothCutoff 9ccae0f5df2546d2a3f155d2556e77918278d3a3 3e2acd2b7b8c95aa78b58ee24c020a35c717e3461a710b556ca25db845c70817 d1670daa520e5f551feddf413c80ae2e2096bffb251ab7998b580f742c117923 4c6d3481b36a4706766de9f05089a1cca5aff92949d79b3eb5bfcdec68020043
MODULE ImbalancedChen.Part3FactorFiberDivisor 085fa868ef867790a4b9915118d0b5c408600db9 888f8a96cfa1fc44e92ba814b5ce657bbc693f839390a1edc48e609ba7195159 093dc754a746d4de68784c4932731760df50ba92e97e1ea394fa6beb338ba915 6bfa106c5e25c364cc788cf7ea6c695a57cc3e592812d212f4309035b4f043b1
MODULE ImbalancedChen.Part3ComplexCRTConsumer a547da059a3798b48ad5def301ec7dd8773a8f9f 6caf0ac115b715d2ba28c6b352d80f4ce4106217dcc4f0e954948f836ad52cc9 6fdc4647bbf258a33569ca8b435ff1e504d9300c7835a4dbc6e919ff9fcbb52e 77816c41351d05516f5436fd09300bb6566fda74fd06a372d0e034947102dbbd
MODULE ImbalancedChen.Part3CleanBetaLargeGCDMajorant df0a52784d54a7d7c62c4a307143a9af41236190 94826ca0668f613e348ddddfa4683820d7d6a99844a0cf3923f7bb90159b6bbb 1e5402df2323925764818b5af8a0f72b6409fcc294b75613d6ee782c560bbd6b 316fdc0b5422ce3381ebb4892061610002156263a41392e0b44c5782b6643c78
MODULE ImbalancedChen.Part3PolynomialResidueDivisorBound bd2755e1ad054d7f3ee47786ae11a8677edda207 7cbc4c842aa4dbf18ab9644465e4983014c8aaf8bd38f74dd1b37a5574a2feda b76903fadd344f8b6c887a2e124aadc048355fd6a4f594b2dcc5bf2a37e3d3ee c9e8adc596ff4aa561da69a75fad31162b3c174cc2dea0a6df03ec812afeeee4
RESTORE_IMPORT_AND_DAG_PASS
3acbb4cd3d4e9a49d69f0a362c4a4157efe40840f2ef2dc7318d31752d79f046  /workspace/line-b-w627-20261206/proper-power-small-cut-20261207/log/AuditProperPowerCut.log
3acbb4cd3d4e9a49d69f0a362c4a4157efe40840f2ef2dc7318d31752d79f046  /workspace/line-b-w627-20261206/restore-proper-power-small-cut-20261207/restore-check.log
740c544f972fa536f5d51b14730b91b0347cc1c8a33a971ceca8991813169546  /workspace/line-b-w627-20261206/restore-proper-power-small-cut-20261207/checkpoint-manifest.json

```

Incremental actual object archive retained on WSL, requires previous joint-singleton-bv archive SHA256 a3b1b44a39bbdf4aaea4034fcc718fb99139985199683abd68b9bf23a11a16c9 and matching base; 52 file hashes verified and isolated restore replay identical. Not standalone production or GitHub Release.

## P2 migration pivot

User reported final backup at codex/p2-lean-cache-20261207@4d5633b91d51501eac7786fa6141558392eaf86b. Connector inspected the actual INDEX.json, README.md, restore.py, verification.json, and incomplete-contexts.json at that commit. Index has 42 contexts, 129 parts, 3 complete streams, 9281941557 unique uncompressed bytes and 75679 unique restored paths. P0 F041/Singleton/Joint and p2-16 SmallTrim are included, as are original WholeCell and subsequent W Fourier/Medium/smooth contexts. The published verification reports original F041 restored kernel replay, 345/345 project modules, 314 bound sources, 31 unresolved source bindings; three P0 regenerated ileans are separate. This receipt is not an independent download of all binary blobs or a WSL restored replay. Three isolated F044 objects have incomplete historical import context. Do not mix conflicting object variants or append arbitrary historical LEAN_PATH; restore with the published original per-context path, verify hashes, then compare actual source/object/import and proof-type/value DAG before transplant. User's approved backup makes it preferable to recover the previously identified 60-module proper-power and 110-module SW import trees rather than recompiling them. Retained moving FineEndpoints cut still requires separate actual inventory comparison. Phase I and frozen original closure deltas 0. Reuse reference attachment unavailable; frozen formula lock used.
