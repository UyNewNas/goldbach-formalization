# 主线 C7：原 retained rank 与先于 N 的共同 mesh

**C7 已通过定向严格编译、公理审计、独立内核检查、10 个实际对象的来源绑定及增量归档恢复。** 验收了 3 个局部必要声明（1 个主消费者、2 个供应者）；原 F086 公式和 S1 终端新增闭合均为 **0**。

## 本轮闭合的精确局部步骤

范围沿用已提交候选 `6031f6358111c5758add1e770a9caf035b2d8f0b`：在同一 selected original W row 与同一 retained rough support 上，原总乘积 cutoff 给出原 rankBound；随后选定一个 mesh，再量化所有 `N` 和不超过该 bound 的 rank；最后直接调用 C6 的完整固定 rank W 恒等式。

| 已验收声明 | 实际作用 |
| --- | --- |
| `selected_W_row_retained_rank_le` | 由实际 retained 支撑推出原有、与 N 无关的 rank bound |
| `exists_selected_W_row_uniform_mesh_budget` | 一个先于所有 N 的 mesh 满足这些 rank 的原 reserve |
| `exists_actual_outerSigma_uniform_rank_mesh_W` | 实际消费前两项和 C6 的 literal 固定 rank W 结论 |

三个声明的名称、参数、假设、量词与完整结论和原候选逐字一致。修复只涉及证明体中的两处有理数到实数转换、一处同一加法不等式；主消费者证明体不变。回放脚本仅把旧 C6 namespace 条目链接到新目录，解决导入遮蔽；没有重编译旧模块。范围复核见 [scope-review.md](evidence/scope-review.md)。

原 `Squarefree`、`retainedRoughTest`、符号、β parity、smooth 权、阶乘、prefix/xi/endpoint/A 条件全部保留。rank 0、d=1 和相等 cutoff 没有排除。

## 实际验收

| 门槛 | 结果 |
| --- | --- |
| strict compile | PASS，6.987109 秒 |
| 3 声明 axiom/type/value audit | PASS，4.531775 秒；均仅 `propext`、`Classical.choice`、`Quot.sound` |
| C7 独立 kernel | PASS，16.635878 秒 |
| 实际对象绑定 | 10 个 named modules 匹配；1 个新 C7 对象、9 个原供应对象 |
| 真实消费者依赖 | 完整直接边 1079 条；11 条指定 value edges 全部核对，包括主声明直接使用两个供应者及 C6 |
| 隔离恢复 | backup/inspect/restore/verify/resolution/audit/kernel 全部 exit 0 |
| 恢复后 audit/kernel | audit 与原输出字节一致；kernel PASS，22.480853 秒 |
| 下载与保存 | 实际 zip、manifest 和 50 个 bundle 条目校验通过，已保存真实对象包 |

最终编译任务：`a81c2f48534c4bebb4fd6c4b7656dbb5`。绑定、归档与恢复任务：`f7ffe519bab040b28f80dae61cc1ea6a`。命令和退出状态见 [replay-receipts.json](evidence/replay-receipts.json)、[cache-gates.json](evidence/cache-gates.json) 与 [restore-acceptance.json](evidence/restore-acceptance.json)。两次失败尝试仍保存在 [task-provenance.json](evidence/task-provenance.json)。

完整 pp.all audit 保存在已验证增量包中，精确路径和 SHA 见 `checkpoint.json`。Git 同时保留 [完整 1079 条直接边](evidence/direct-dependency-edges.json)、[11 条关键消费边](evidence/consumer-edge-check.json) 和 [依赖摘要](evidence/direct-edge-summary.json)。原 `replay-result.json` 是归档之前的阶段回执，其 `ARCHIVE_PENDING`/`archive_restored=false` 保持原义，最终恢复状态以本检查点为准。

## 依赖来源边界

实际来源、对象哈希、历史回执与 resolver 路径见 [resolved-source-object-manifest.json](evidence/resolved-source-object-manifest.json)。**BoxCertificates 使用原已验收 donor，不能冒充当前分支模块的编译对象。**

- 实际已验收 source Git blob：`d9015557e57e1f71dbbc595b7567aa573ee792f9`。
- 当前 C 分支 source Git blob：`c2ababe249940afa7d9f2a6713eda5fc7245886d`，整个模块字节不同。
- 本目标所需 `capLower`、`wholeBoxEligibleTest`、`selectedMassQ`、`WholeBoxEligible` 四个原定义经比较相同；保留真实 donor 的精确源码与历史验收。见 [来源比较](evidence/box-donor-source-comparison.json)。

`ActualRoughVectorEndpointBudget` 依据精确历史源码的编译来源和已验收 RoughRank 的直接导入对象哈希绑定，没有宣称本轮对该 donor 做了新的独立 kernel 检查。其他旧回执中“本轮/current”用语属于其原历史轮次；本次新编译对象只有 C7。10 项 named binding 不等于完整生产传递依赖从源码重建或接受。

## 对象与归档身份

- 最终源 SHA256：`772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2`
- `.olean` SHA256：`d6128db56eb830f7d0b889eb164002cd00385704bf023c014bd778e492f144e5`
- `.ilean` SHA256：`1923fbc9e7fb0523c50c1bd19ed59f2d4df717df24b2a6b0ef928e575cdca31d`
- 包名：`f086-w-uniform-rank-mesh-20261208.zip`，358810 bytes，50 个 bundle 条目。
- 包 SHA256：`c080e356c9f343f2ee744f8bad4fa711244631bae096b2bfcedc8796ebed17a9`
- manifest SHA256：`18ca8c1526b2648c942d4ced90ddba7dc881c95a3a766fa29992b404d2ee79f7`

包仅归档 C7 的一个实际 `.olean/.ilean` 对和源码/证据，继续依赖固定工具链及旧 C/B donor objects。C6 的实际增量包与恢复已补齐（包 SHA `5eec18e66018761463044b0c7b053a9dae3adae12cef0f96f61410836661992e`）；C6 和 C7 都不冒充完整传递依赖包。缓存工具仍为 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`，未修改或重新开发。

本轮只读 Release 通道检查确认编译环境公共 GitHub DNS 解析失败、没有 `gh`，连接器也没有 Release/资产写工具；没有尝试上传或重试登录。**Release 未发布**，保存对象包与 Release 发布状态分别记录。见 [本轮通道回执](evidence/release-channel-check-20261208.json)。

## 终端变化与下一步

C7 的实际 retained-rank、先于 N 的共同 mesh 及其完整 C6 消费链由 SOURCE_ONLY 升为上述局部验收状态；新增必要局部祖先 3，新增有限证书覆盖 0，新增原 F 公式闭合 0，新增 S1 公式/终端闭合 0。

all-rank 求和、total scalar norm、真实 prefix/policy 覆盖、crossing/order/rough-wall 预算及同一实际系数的 SW/PP/density/`h₁₀₁₁` 仍按原 F086 消费者的真实缺口处理。下一步先定位该消费者所缺的原 finite-rank 接入前提，直接复用 C7；不自动创建下一节点或扩大证明范围。
