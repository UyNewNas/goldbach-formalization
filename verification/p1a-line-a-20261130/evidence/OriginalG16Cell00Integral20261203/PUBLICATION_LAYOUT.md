# 本轮发布文件说明

本目录保留可直接阅读的验收说明、状态增量、编译／内核收据、日志及最终来源审计。

完整的 83 文件树位于 `OriginalG16Cell00Integral20261203.tar.gz`。解压后目录为 `OriginalG16Cell00Integral20261203/`；README 中的 `src/`、`dependencies/`、`analysis/`、`reference/` 以及完整失败记录均按该目录解释。完整 `SHA256SUMS` 和 `artifact-manifest.json` 也以解压目录为校验根。

两个本轮新增 Lean 模块另发布至仓库既有源码区：

- `verification/p1a-line-a-20261130/sources/ImbalancedChen/P2OriginalSaving16Cell00Integral.lean`
- `verification/p1a-line-a-20261130/sources/ImbalancedChen/P2OriginalSaving16Cell00OwnedIntegral.lean`

源码字节与包内版本及最终内核收据一致。提交不改变原 G16 完整数值端点，原 parsed archive 核内绑定与主线 A 终端仍为 OPEN。
