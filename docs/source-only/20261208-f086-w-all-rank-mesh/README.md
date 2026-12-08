# F086：同一选中 W 行的全 rank 有限汇总

该目录沿用工程的 isolated/source-only 路径约定；实际验收层级以 [检查点](../../dev/mainline-c-f086-w-all-rank-mesh/checkpoint.json) 为准。

源码只新增 `ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W`，直接 import 已验收 C7 `ImbalancedChen.P5OriginalWUniformRankMesh`。它保持同一 selected W 行与全部原条件，把 `r = 0,…,rankBound nu epsilon` 的 C7 精确恒等式汇总成全部 retained rough support 的恒等式。

没有修改生产 root import、旧 Lean 源码、工具链或 lockfiles。总 scalar norm、prefix/policy 全覆盖、wall 预算以及实际 SW/PP/density/h₁₀₁₁ 仍开放。

定向验收入口为 `src/AuditWAllRankMesh.lean` 和 `src/ResolveWAllRankMeshImports.lean`；复现实务及实际回执见对应 dev 目录。
