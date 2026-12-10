# F043 — fixed .5978 two-long band acceptance

Baseline 8e91fad2e27dd8fb5416e7ec5e9a7befa5dbcb6d. Source commit 76387d8c922fcea8e28525d7856b8f2e7f94be0d. S1 b=3/4, frozen F041/F043 and S2 unchanged. Promoted the exact archived candidate bytes, Git blob f66b63e94d7d33c6436cda4a96d2f1c556f70bc6; the historical candidate-only comment is preserved to keep the accepted source hash identical, and is superseded by this receipt. No replacement of prior .6 declarations.

## Verified declarations
ImbalancedChen.P3BActualTwoLongBand5978.eventually_twoLongJointSignedError_logAccuracy_band5978: physical cap floor(N^(5978/10000)), short mass exponent s<1033/10000, original roughness, variation, coprime target, coefficient norm and joint mean mass conditions. Completion exponent 8967/10000.
ImbalancedChen.P3BActualTwoLongBand5978.eventually_occupied_band5978_retainedMode_logAccuracy: original occupied row block-pair and modeBlockMass, original finiteProductSignedError and widenedCarrier, literal two cross-group one/log slots, frozen endpoint product <=N^(102/1000). Short log loss paid by exponent 1/2000, actual mass exponent 41/400, total 9992/10000 before internal Brun reserve. Same quantifiers as original .6 supplier. This proves the actual mode estimate for a common signed modulus carrier, NOT the owner-dependent general residual.

## Evidence
Slava's Compile Env, Lean 4.33.0-rc1. Isolated /workspace/b-f043-band5978-verify-20261210-bvVqsG. Source exactly retrieved from 8e91fad, canonical module path; 1131 symlinks to existing accepted objects in /workspace/b-f043-low-projection-20261209-r1/lib and its parent-lean-path.txt. No cache modifications or full rebuild.
Compile task 6451f66ed9424258bf733f9fbdd22224: exit 0, elapsed 20.75s, RSS 7496032 KiB.
Independent leanchecker task c2e4a7cfeb2648d59ab2b4afce6d89e3: exit 0, elapsed 20.61s, RSS 6752364 KiB.
Both #print axioms [propext, Classical.choice, Quot.sound]. Earlier ambiguous-name failure no longer present. No explicit sorry/admit/native_decide/unsafe/new axiom.
Source SHA256 78f3e524253de4dcd16eb73f5580541b6f5e2ed5d0fd89e2f31f9ac01af96052; object SHA256 b7a09b117409a612b925d484840ec7a930cc4de23658cefcf140ef6c1526086b. Same hashes before independent replay. GitHub promoted source blob exact match.
New object retained locally; no Release archive or clean Lake root rebuild. The previous blocked correction request was not treated as accepted; this new user-requested focused build of the archived candidate actually succeeded.

## Next minimal necessary node
Restrict the original highCellErrorAbove to actual retained even raw q>N^.5977 and <=floor(N^.5978), q>max(D,R), small factor 1. Existing eventually_large_raw_word_in_owner_complement gives all owner-specific masks on this subset; verify exact coefficient and unique factorization and recombine using Row.mode_error_eq_sum_medium_discrepancies, hCaps/hU, and highDiscrepancy 0 = discrepancy on N-coprime positive moduli. Apply the newly accepted mode theorem. No general rectangle library. Actual signed slice integration still unverified. Other owner-dependent masks/rows and full high-modulus remainder still OPEN. F041 same-family applicability and matching density OPEN. New accepted proof declarations 2; new frozen formula closures 0; new numerical coverage 0; no A/C/G19 changes.
