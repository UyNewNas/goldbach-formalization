# Round 37–38 — verified through050 and analytic R10 recovery
Original frozen manuscript b09e5791235ea2249ebc100db9d728251b276efa; V4 scope unchanged.
F082 run 49075444917/job 150958283599 completed success, actual Trace011..030 PASS, artifact 16660624920. Run 49078450854/job 150968062194 completed success, actual Trace031..050 PASS, prior checkpoint restoration and all 68 source/object hash checks passed; artifact 16662890207, 24683393 bytes, SHA256 bccc5ac7b35adf98eab04a1f84444afa7622e1f990ac822e609187657e1a0c30. Cumulative 50/154; no independent serialized replay claimed. The transient retraction of through030 was erroneous; actual logs support the original count. Resume070 run 49081741673 has passed immutable source and through050 restoration gates, compiling 051..070; no new module PASS inferred. No regenerated certificate.
F076 independent CI R10 run 49082195500/job 150979495593 fixed the earlier cache argument failure (Lean core modules passed to Mathlib cache) and package target syntax. Both pinned dependencies actually installed and Mertens supplier built. Strict per-module PASS for NormalizationGrowth, SingularSeries, MassDomain, UniformMesh, AffineWall, MeshCover; hashes below. Entire job failed, not full formula acceptance. Artifact 16662459593, SHA256 65a0440b648fcb1d696861dd39aeeba13e1889318655b6fd845a9d704dfad208.
```
c4a4544c29ae04cbcedc1f62261cb805bfa9e0f473aaf532c098b724624c9286  ImbalancedChen/NormalizationGrowth.lean
12e44886d5f17db7b59698497868352aaacac28544c1db1c27b2da8410edcef1  ImbalancedChen/NormalizationGrowth.olean
ff771bfd1018fc0efaed6a56c26473033787d0de1949f737ef1012d024c9b2b3  ImbalancedChen/SingularSeries.lean
09b35699dc5eaf32bd81b1ea4c5196abec5925b16c475773c261c839e1142150  ImbalancedChen/SingularSeries.olean
6dba2250c06781d38d2455f48ba0187f32c39ce6a1bde9db27f0781caad16de9  ImbalancedChen/F076V4MassDomain.lean
922973527bb8707d07205c8cf6fc06298e92024764f47bbc863802544ce9ed53  ImbalancedChen/F076V4MassDomain.olean
01805c346f5c92ea2e721f5c907ba6e07731148505d3b43550bf4826dd9792de  ImbalancedChen/F076V4UniformMesh.lean
c6d0f4840974912723883bf5e42e9c723535c5f6933f2850417c893817d7fa54  ImbalancedChen/F076V4UniformMesh.olean
9c469ff24f52cb8ed56cfb8d02f042bf2f60e59f77808b1f22449c7d9da023f8  ImbalancedChen/F076V4AffineWall.lean
882df68331c3c71a93e2c8115faabe0f0ebdeec7841185deaa9a699843993660  ImbalancedChen/F076V4AffineWall.olean
3f961142aab2cf186e89984721ed059334c2385bbd50863aec0ba7dfe3ff4ea9  ImbalancedChen/F076V4MeshCover.lean
999d90076f2880476d04b8aed8e3f476dda15ee538f5acefa06c4b63125edbc7  ImbalancedChen/F076V4MeshCover.olean
```
WallMass clipped_interval corrected by sub_le_sub then exact interval_width, commit a15773d56dd24dd30b1cb822ac3ca0aa8910d817. LabelProduct corrected scalar extraction and Fin embedding, commit 383a2e976ff95c0c49524c9418a3fb7ceab0fb06; finite-label M must be a fixed multiplicity bound independent of N, not the growing count of all tuples. Original label adapter remains open. EulerBinding corrected finite induction without unfolding markedPrimeFactor, removed redundant ring after field_simp, commit f8b5aaafb4d886334d6897a1bd97597e931a7cff. Exact collision formula distinguishes p|N (1/(p-1)) from fresh p (1/(p-2)). CollisionCorrection candidate commit 4dfd2c338da70e862df91b62fa6d65a43add2626 still uncompiled; repeat slots separately paid.
Local retry eec0b823513245f18ba33cf04eeaf730 queued; uses prior accepted AffineWall object exact SHA256 29777328818270419249a5d97fdf0bc1b0df880a9fe6f0c720f97388d9bbd1f6 with existing same-interface dependencies. R10 latest source separately accepted; local object not claimed byte-identical to latest source. Next collect actual retry, compile collision closure only after EulerBinding PASS. F078 historical objects not recovered; F043/F045 actual count licenses and fixed original branch rectangle integration/normalization remain open. No formula-level promotion or ledger change.
Prior round37 receipt failed JS string parsing and was not saved; this consolidated receipt replaces it.
