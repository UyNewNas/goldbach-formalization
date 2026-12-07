# S1 distribution target interface — 2026-12-07

Scope: existing F041/F043/F086 cut only, b=3/4. Baseline eb29daf6463a587de9a29c682cb751f1f1ac7d01; locked short formula blob 58f5cad3f9285cd1b42a6d73b671b435b0ba8af6. The prior MarkedWholeBoxTensor source transfer was blocked by platform safety checks; no repeat or alternative transfer attempted. This module is a separate direct import of WholeCellPP, not a replacement for MarkedWholeBoxTensor.

## Exact source and validation

Original source-only overlay docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3DistributionTargets.lean, Git blob be7ddd6b28d3374e3f7c66f023e37eb2dbacd124, SHA256 5f7b435147ad272aed0f48ef604f413e415830572f0fb18a53a33dde62f6aa78, exact historical grouping-cut source hash. The declaration body from namespace ImbalancedChen.Part3 onward, ignoring surrounding whitespace, matches the production file at the same commit (blob 178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6) exactly, 7103 characters. Only the preexisting overlay import/comment changes distinguish them. No source edits.

Slava isolated compile task 9c5184f615a541988ec0a46c41d3d546 exit 0; Lean 4.33.0-rc1. lean -j1 --root=<round>/src -o <round>/lib/ImbalancedChen/Part3DistributionTargets.olean -i <round>/lib/ImbalancedChen/Part3DistributionTargets.ilean <source> (4.08s); strict axiom audit lean -j1 -DwarningAsError=true (4.04s, 91 owned declarations); independent leanchecker --verbose ImbalancedChen.Part3DistributionTargets (4.45s). All gates exit 0. Only propext, Classical.choice, Quot.sound.

Direct imports SHA256:
- Mathlib e892e6a12f88904deda4ca98d9a938c5c0b9befbc92f378b85de7e7c0fb28a69
- ImbalancedChen.PanProductGridRanges 292dfaaea86b73c84d67a69a3226b161bb5f3408175d68c68dba9986fe83534e
- Mathlib.Analysis.Complex.Exponential 5d521a7fbe0840a43c5c065871ade7671c74dea91315bafc8e0720dd8dc18443

| Definition root | All visited | Type references | Value references | Unresolved |
|---|---:|---:|---:|---:|
| RestrictedMediumObligation | 16337 | 3317 | 16196 | 0 |
| UniformPrimeProductTarget | 16441 | 3331 | 16302 | 0 |
| primeProductSignedError | 5881 | 1284 | 5811 | 0 |

These are definition dependency closures, NOT proof of the proposition. Actual value references of RestrictedMediumObligation include MediumAdmissible, UniformAuxiliarySW, RestrictedMediumTarget; UniformPrimeProductTarget includes primeProductSignedError and both labelled tuple/product definitions. Signs, coprime mean, all-A and common threshold are unchanged.

## Cache

/workspace/line-b-w627-20261206/b-w627-distribution-targets-20261207.zip
84190 bytes; SHA256 198500b2d883d2a5d3f99d6489eb02fdd1bd3cca2675843d3c035783df9f9d5c.
Manifest SHA256 5f6e1de4ee4b415ea7d8d41233fd5173319cfdb7a69207006909c004110e3f7f.
olean SHA256 55af2133b4f6910088f909d5642f354c367a6cc6d9e5d7814a547550b41ab907
ilean SHA256 21a4f7d27a5fa8601ef483e8aa6d9c4ac42f31bc6240d4c1637d247533896af9
compile log SHA256 3e733c524f15b360eed7e41a51234e0107577c9e5f4e2b6c96e852e8d7be0953
audit log SHA256 0c256331443b1858322e706efcf592670d011472da65a02b273b188d68c52740
kernel log SHA256 ad850de95bc3034470f9094195dec2cdabf1b5731ad130a486dc660da098d85b

Restore task 7badcc5164c54dc3b77e8f241602ecdd exit 0. Nine manifested file hashes passed, separate restore-distribution-targets-20261207 using prior restore-common-beta-complete-20261207 overlay and affine base. RESTORE_IMPORT_AND_DAG_PASS; original/restored audit log identical SHA256 955d515f32ab4a86bcbdd28d78592882d3de2429a3757de34c691e4c0f6cd119. Actual archive retained, requires prior matching base and Mathlib, not standalone. GitHub Release upload still unavailable; this commit is not a remote binary backup.

## Terminal delta

Before: MarkedWholeBoxTensor, WholeCellGeometry, WholeCellPP, Part3DistributionTargets absent from local cut. After: exact Part3DistributionTargets recovered, three others still missing. No new mathematical theorem, no F closure, no S1 terminal closure or finite coverage. WholeCellGeometry requires beta; WholeCellPP requires ordinary_retained_of_box_gate and actual_row_coefficient_at_residual_rank in MarkedWholeBoxTensor; do not substitute or create additional hypotheses. Existing F041 classical spectral inputs and actual uniform PP applicability remain open. Already accepted f041RestrictedMedium_of_classical_spectral_inputs is conditional on its explicit ClassicalInputs, not unconditional F041. See existing f041_classical_medium_20261203, f041_classical_input_registry_20261203 and f043_all16_computed_w_medium_family_20261203 evidence. PaperLib prior screening not repeated; no new math undertaken. No changes to production proof source, A/C/G19 or S2. Plugin reference attachment unavailable; existing frozen lock used.
