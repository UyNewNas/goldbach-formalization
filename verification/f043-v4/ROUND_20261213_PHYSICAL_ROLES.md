# F043 V4 physical roles — round 3, 2026-12-13

Source commit: bcbd40b23b8d836cfefc6afe52a78f66c6242e90
Source: ImbalancedChen/F043V4PhysicalRoles.lean
V4 source: F043.6.roles, F043.6, F043.word.rev1; Analysis.md section 3.
Source SHA256: 837a9720323a5a2a5c38c9b287271a783ae699fecd02b9ef004783204b7f8574
Object SHA256: f4fb2e89dd9c92883f1a838dc037716ceb2de717ec2d54c7ac88a28a36e7e44d
Slava's Compile Env task: 137ee9850ef541928cb1dca338291cea; exit 0; elapsed 2.49s.
Lean 4.33.0-rc1. Command: lean -o F043V4PhysicalRoles.olean F043V4PhysicalRoles.lean.
LEAN_PATH: /workspace/b-f043-band5978-verify-20261210-bvVqsG plus /workspace/b-f043-subhalf-20261207-oa56vked/lean-path.txt contents.
All six printed axioms contain only standard propext, Classical.choice, Quot.sound (or a subset).

Actual half-open label membership and strict prime comparisons determine physicalOrders. Every injective assignment of the same length with values in the strictly sorted physical prime list and satisfying these conditions is represented by exactly one permutation. The full coefficient on that actual sorted squarefree product equals the actual fine word multiplicity, hence its normalized weighted role sum is exact. Arbitrary per-assignment weights remain separate; the residual sign is not replaced by full-product Mobius.

Status: isolated build PASS with historical restored dependencies. Not a complete node acceptance, clean dependency rebuild, independent kernel replay, or CI run. Still required: bind role-label map and precedence to each actual frozen marked query; group-factorial ratio and physical three-group atom expansion, preserving attachment and residual sign; actual q=35 negative test; free-marked count criterion before simplifying to M_res. F043.9.rev1 and F043.11.rev1 unchanged. No production branch modified.
