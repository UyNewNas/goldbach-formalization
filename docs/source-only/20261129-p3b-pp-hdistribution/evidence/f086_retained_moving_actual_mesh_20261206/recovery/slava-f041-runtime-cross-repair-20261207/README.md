# F041 restored historical variant and IR facet repair — 2026-12-07

Scope: S1 b=3/4, existing F041 shared analytic path. B baseline d77b70380e31f47a56e1d1d655c87af118e3430e. P2 backup commit 4d5633b91d51501eac7786fa6141558392eaf86b. No new mathematical theorem, hypothesis, locked formula, proof expansion, source edit, or A/C/G19/S2 modification. No calls to retired P2.

## Runtime diagnosis and repair

Task 8cf2b4f3adaf44fd99d2ae9526804c3f exit 0: minimal import Batteries.Linter.UnnecessarySeqFocus fails with the restored package and passes on fixed WSL package. Lean 4.33.0-rc1 Environment.lean readIRPartsOfMod explicitly returns empty IR parts if .ir.sig is absent; archived .ir exists. Supplement exact matching local package .ir.sig after checking both existing .olean and .ir byte identity. Task 1f97bc401aac48b6b5f330b518a62029 matched 8678 official signatures; deliberately stopped on one mismatched Mathlib.Analysis.Analytic.Composition and 30 nonofficial module path instances. Task c02b051806004939a24e0006cd031aad matched all 30 (Architect and PrimeNumberTheoremAnd); initially failed namespace-directory shadowing. Full per-root mirrors preserve prior original namespace selection, no archive edits. Task 3f8c35e7fe1049928fdab00aeb37ca93 ordinary strict F041 import and #print axioms PASS, 9.52s. Composition historical .olean and .ir retained without unmatched signature; this exact test does not require it, but remains a known facet exception. The original P2 artifacts are not overwritten. Singleton/Joint native overlays prepared but their full audits not completed.

## Discovered historical missing proof dependency

After correcting an audit-only namespace/monad/count typing issue, task 2cc257ed27db4370b2ec908897355d72 reported 85952 refs, unresolved ImbalancedChen.Part3.M001.exists_actualDyadicRetainedCrossE1_power_saving. Ordinary #print axioms alone did not reveal this. Task a36267f40e924996a515851d247fd548 verified env.find?, env.checked.get.find?, and nonexporting env.find? all false, no owning module index in the original environment. Prior terminal-only replay is not sufficient for full proof dependency closure; original snapshot must not be called a complete audited F041 proof.

Exact historical donor in p2-07:
- /workspace/line-b-f041-medium-return-20261203-w6qnQ8/lib/ImbalancedChen/P3BM001ActualCrossNonzero.olean, SHA256 8bf2c695719a32ce028d1e301f9ec935106033c7c321706d2a6b103c061f957c.
- old P0 object SHA256 21e3b1cd05feb8d1a196fa9dded1109f726781cd29bdd8cf5402589146b72075.
- published source SHA256 8dbf3184c01b7c0f3530266324c20433e5837a931372fed69d667ee3c60b2cd2, Git blob 4121efc2472f66d8c327677b214c3cabce5b1681 matches current B source.
- task 9c086dce7b2d49658d670659121dcaec: donor's 11279 transitive import objects match F041 (zero differing/missing). Singleton differs at one dependency, Joint at eleven. No transplant to those two.
- restored existing theorem exact hypotheses sigma,c0 positive, MediumAdmissible B sigma kappa c0 a, uniform threshold/constant before B,kappa,a,j,k; actualDyadicRetainedCrossE1 norm <= C*(a.U^2/(2^j*a.Q1))*a.scale^(-sigma/2). No weakened or new statement.

Isolated repair f041-cross-repaired-20261207 replaces only this module variant and companion facets. Other terminal objects unchanged. Task 12f87437ba90431ca430da4ea10eeb7b: strict import and named axiom checks pass, donor leanchecker pass 5.02s; subsequent symlinked CrossEstimate enumeration failed, not a kernel proof rejection. Task ed0e90bc272447168168e64c6b17e641 physically copied the two same-byte root objects in the isolated mirror, verified SHA256, CrossEstimate kernel replay 5.12s, F041 terminal replay 5.01s. Strict full type/value audit 41.73s exit 0.

ROOT ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs; refs 91042; type refs 16438; value refs 90216; unresolved []
AXIOMS [propext, Classical.choice, Quot.sound]
ClassicalInputs type true, value true.
PROJECT_DECLARATIONS 4095; PROJECT_MODULES 357
AuditF041.log SHA256 d5b1ee2dcfdff02ab66f6398f17a5195069b073aa8cb7b0a67c41959ff051039
p0-f041.project-modules.json SHA256 d4d4f843ce5f5ecdebd055b5330375b26842b22950057c21ca68e212987ca37e

Historical 345/3930 graph counts superseded for this corrected full traversal; do not equate the different traversal algorithms or infer exactly 12 new mathematical modules. Recompute actual source-binding coverage for the repaired 357 modules; old 314/345 source-bound count is not automatically transferable.

## Actual supplementary archive

Task 8f0a5bdc79284e3ab423befe33cf4e9d exit 0. Archive /workspace/p2-migration-20261207/p0-replay-20261207/f041-runtime-cross-repair-20261207.zip, 7632404 bytes, SHA256 89720ca1be31ebf0c1baed10e90c2ebdc008789d49d2de0dfbbb118f2894ab14. 8725 manifested files verified, including 8708 actual .ir.sig files, correct CrossNonzero source and actual objects, unchanged consumer/terminal objects, logs and manifest. Requires the original user-restored backup. Reconstructed independent context from original snapshot and extracted signatures/replacement, strict import and named axioms PASS, F041 leanchecker PASS. Restore root restore-f041-runtime-cross-repair-20261207; lean-path.txt is the local working import entry. manifest SHA256 2a393e450ce2fcdbff57669f548b379eb3a26ce92920795851378b472f803997; restore-import log d944a353f23beee772787ef0f5c50d36e95c094af9207438b8331e2727233d24; restore-kernel log 2c2975e21b2793f7a7a70e407a8b959c168418555d1c44f5112fc5acb89ab6a5. Supplemental object archive remains on user's WSL, not uploaded to GitHub Release; original P2 backup unchanged.

## Remaining terminal cut

F041 repaired conditional proof-value closure verified; actual same-spectrum ClassicalInputs applicability remains explicit and open. Singleton/Joint original imports use the same older CrossNonzero variant, but their complete value graphs still require independent audit; donor import variations prevent blind replacement. Next check needed exact source/consumer and variant-compatible rebuild/replay only where required, without recreating a full large historical chain. Original complete F043, retained moving family, Full87 non-Brun complement and hUpper remain open. New S1 closed formulas 0, new original frozen closed formulas 0, numerical coverage 0. Reuse-first reference attachment unavailable, frozen formula lock used.