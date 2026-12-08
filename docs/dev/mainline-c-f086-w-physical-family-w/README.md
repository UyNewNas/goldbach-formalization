# 主线 C6：固定 rank 原 W 行的物理家族恒等式

**C6 原证明验收保持；2026-12-08 已补齐实际编译对象归档、隔离恢复、公理审计、独立内核检查和持久保存。** 本次只处理恢复证据，没有改动证明源码、重新编译 C6 或重编译旧模块。

## 固定的证明范围

原声明：

`ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W`

在同一 selected original W row、固定 rough rank、原 prefix 端点分离与 `xi` reserve、固定 rank mesh 预算及原 `A` 区间下，Geometry 给出每个原 atom 所需的 Trace 与不交性，C4 给出 W atom 表示，C5 给出 literal `outerSigma` 固定 rank 家族分解。结论仍是原物理有限和等于原 W triple sums，且各 atom 的三个系数逐整数一界。

原 `(-1)^r`、rank parity β、smooth 权、residual 与外置阶乘因子、原 rough gate 及完整模数的 `Squarefree` 均保留。完整 F086、`h₁₀₁₁` 和 S1 终端没有因此闭合。

## 历史证明与本次恢复分开记录

原 C6 证明提交为 `7b1e17c71f6ba93bd84c31d7493e6a0a621e9e66`；本次读取的检查点位于 C HEAD `6031f6358111c5758add1e770a9caf035b2d8f0b`。

| 验收事项 | 证据与状态 |
| --- | --- |
| 2026-12-07 原 strict / audit / kernel | 保留 task `7d52a5ff3d894a79aec69a04e75f8a30` 的 PASS；不计作本次新编译 |
| 2026-12-08 源与对象绑定 | C6、C5、C4、Geometry、LogPrime 共 5 项匹配，旧对象原样复用 |
| 实际消费者边 | 完整 462 条 type/value 直接边已下载；20 条指定边核对通过，其中 type 16、value 4 |
| 增量归档 | 实际 1 个 C6 `.olean/.ilean` 对，连同精确源码及证据，共 39 个 bundle 条目 |
| 隔离恢复 | task `2e2e9375bd444726ac143c1b64bb07b5`，backup、inspect、restore、verify、resolution、audit、kernel 全部 exit 0 |
| 恢复后 audit | 与原 audit 输出字节完全一致；仅 `propext`、`Classical.choice`、`Quot.sound` |
| 恢复后 kernel | PASS，16.790865 秒；这是恢复对象的独立检查 |
| 下载与保存 | zip、manifest 及 39 个条目已逐字节核验，实际对象包已保存 |
| GitHub Release | 本次未尝试上传、未发布；本轮只读探测仍显示 GitHub 域名解析失败，原脚本中的旧说明另作历史记录 |

原始 2026-12-07 编译与 Geometry 验收内容完整保留在 `checkpoint.json` 的 `historical_checkpoint`；本次证据见 `archive_recovery` 和 `archive`。旧归档提交没有返回 task ID，其执行未知的历史状态保留；本次只读确认没有现存归档输出后，才运行上述新任务。

## 对象与增量包身份

- C6 源 SHA256：`6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a`
- C6 `.olean` SHA256：`406e37e916a0e1f2e43cd27c30a3c9e867e30b422e994f2aeaec081f33860662`
- 包名：`f086-w-physical-family-W-20261207.zip`，200448 bytes。
- 包 SHA256：`5eec18e66018761463044b0c7b053a9dae3adae12cef0f96f61410836661992e`
- manifest SHA256：`8bcf3d789070b1af0f4f7aaf3bf203932d55aaf2200d892f960656eb04543d0e`
- 缓存工具固定为 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`；没有修改或另造缓存工具。

这是 `explicit_selected_files` 增量包：只含 C6 新增模块的实际编译对象，恢复依赖原 C/B donor objects 和固定 Lean/mathlib 环境。恢复演练核对了 4 个旧 donor 对象，并未把这些外部对象算作归档覆盖，也未宣称完整传递依赖包或全项目重建。

## 本次终端变化

已解除的是 C6 对象下载、归档与隔离恢复的证据缺口。本次新增 Lean 声明、已验证数学祖先、有限数值覆盖、原 F 公式闭合和 S1 终端闭合均为 **0**；此前 C6 已验收的一个固定 rank W 家族声明继续复用。

同批次 C7 已消费这个不变的 C6 供应者并通过定向编译、审计、内核与归档恢复检查，见 [C7 检查点](../mainline-c-f086-w-uniform-rank-mesh/checkpoint.json)。原 all-rank 汇总、total scalar norm、真实 prefix/policy 覆盖、wall 预算以及 SW/PP/density/`h₁₀₁₁` 等仍按实际 F086 依赖处理；本次归档不扩大其范围，也不给这些义务新的闭合信用。
