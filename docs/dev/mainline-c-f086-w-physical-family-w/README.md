# 主线 C6：固定 rank 原 W 行的物理家族恒等式

## 本轮目标

在原 selected W row、原 prefix 端点分离与 `xi` reserve、固定 rank 的 mesh 预算和原 medium `A` 区间下，将 C5 的 literal `outerSigma` 物理家族分解实际接入 C4 的 W 三组表示。

本轮仅新增 `P5OriginalWPhysicalAtomFamilyW.lean` 一个模块、一个公开主定理，没有新的顶层定义或私有 helper：

`ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W`

结论是：对同一原 `outerCells` 家族，每个 atom 的 `gamma1`、`gamma2`、`rho3` 均逐整数一界；原 small/prefix/retained-rough 支持上、满足 `d.primeFactors.card = r` 的 literal `outerSigma` 和，等于这些 atoms 的原 W triple sums 之和。

## 实际证明消费链

1. **Geometry → C4：** `actual_W_halfopen_atom_preconditions` 对每个原 `J ∈ outerCells` 供应实际 computed Trace 与字母表不交，传给 `actual_outerSigma_fixed_atom_W`。强 Z cutoff 从同一原 `xi` reserve 局部推出。调用者不需另交 `∀ J, Trace` 或 `∀ J, Disjoint`。
2. **C5 → 家族结论：** `actual_outerSigma_fixed_rank_mesh_decomposition` 保持每个原 retained `d` 的唯一 mesh 归属，随后以有限和逐项应用上述 C4 等式。

所有行常数仍属于同一个 `j/N`。原 `(-1)^r`、按 rank parity 选择的共同 β、四 smooth 权、residual `M_res` 及外置 `M1*M2*M3/M_res` 均保持。左端保留完整模数的 `Squarefree`；右端仍为

```lean
Fret q = if Squarefree q then retainedRoughTest N cap w Z L H q else 0
```

因此没有把 outer-cell 成员关系当成原 rough gate，也没有消去全局 squarefree。原 crossing cells 和空 rank 沿用现有全范围接口。

## 原稿范围与后继边界

依据冻结 `coefficient-appendix.tex` 的整 atom endpoint W 分组、原 residual 阶乘恒等式及先 reserves 后 mesh 的参数顺序，本轮只完成上述**固定 rank、固定原 W 行的精确有限家族恒等式和逐 atom 一界**。

本轮未证明 total absolute scalar norm、all-rank uniform mesh、prefix 全族/其他 policy 的统一覆盖，也未完成 crossing/order/rough-wall 误差预算、去 squarefree 的 collision 估计或 analytic tensor expansion。SW、PP、density、`h1011` 和 F086 完整结论仍未闭合。

后继工作只允许沿原 F086 消费者所需的必要祖先推进；不得因本轮恒等式新增稿外证明义务或扩大到独立解析项目。**完整原式 F 闭合增量：0。S1 终端闭合增量：0。**

## 已实际完成的验收

基线 C HEAD：`6ca67fed3af116a1303fc97b8ebfae52f33139e3`。

| 项目 | 已取得的结果 |
| --- | --- |
| 最终源 SHA-256 | `6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a`，157 行 |
| 新模块对象 SHA-256 | `406e37e916a0e1f2e43cd27c30a3c9e867e30b422e994f2aeaec081f33860662` |
| 验收 task | `7d52a5ff3d894a79aec69a04e75f8a30` |
| strict compile | PASS，27.558 秒 |
| audit | PASS，4.609 秒 |
| 新模块 kernel | PASS，22.848 秒 |
| 当前 Geometry kernel | PASS，16.449 秒 |

本轮使用锁定工具链和前序工程依赖缓存；上述结果不等同全工程从源码独立重建。

## 归档、提交与后续恢复

本目录是已观察到 strict / audit / kernel PASS 的源码检查点；**C6 编译对象归档和恢复尚未验收**。归档提交遭遇编译服务连接超时，未返回 task ID。后续只读查询同样超时，因此不能确定归档任务是否执行，也不能填写 archive/manifest hash 或 restore PASS。

已读回的结果和精确源码保存在本提交中；`evidence/observed-verification.json` 明确标注它是工具返回记录的本地整理。144 条已读回的 type/选定 value 依赖保存在 `selected-observed-direct-edges.json`；完整 462 边及 pp.all 输出仍位于远端原 audit.log，未冒充已经下载。

远端工作目录：`/workspace/c-f086-w-physical-family-W-20261207`。恢复连接后先读取 `archive-metadata.json`、`restore-acceptance.json`、`cache-gates.json` 的实际状态，避免重放可能已受理的任务。`recovery/` 保存本轮核对与增量归档脚本；`prepare_checkpoint.py` 在真实编译对象、归档、恢复和保存记录齐备后才允许生成完整验收检查点。原 C5 归档和源码保持不变。

本轮尚未发布 GitHub Release。已取得的公共 API 探测结果为编译环境 DNS 解析失败；这不是“编译环境原则上不能上传 GitHub”的结论。当前源码通过已有 GitHub 连接器保存。提交是否最终到达远端以分支 readback 为准，检查点不把提交前的状态写成已完成推送。

新数学量仅为 1 个必要的固定 rank W 家族消费者；完整原式和 S1 终端闭合均为 0。增量归档成本目前未知，未另开其他环境的全工程重建。
