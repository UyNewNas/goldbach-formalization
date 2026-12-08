# C7 最终限定范围复核（2026-12-08）

结论：**范围复核 PASS。三个公开定理的完整声明逐字一致；修改仅为三处证明体修复、一处状态注释和回放目录的依赖对象复用。**

比较对象为已提交候选 `6031f6358111c5758add1e770a9caf035b2d8f0b` 的 `P5OriginalWUniformRankMesh.lean`（SHA256 `4680201aa9c82d7d2d62d0240987dedffbaffcb48501f4f93ad5da3102def043`），与本轮最终源码（SHA256 `772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2`）。逐个提取 `theorem` 起至最终 `:= by` 前的完整声明并比较，结果如下。

| 声明 | 名称、参数、假设、量词与完整结论 |
| --- | --- |
| `selected_W_row_retained_rank_le` | 逐字一致，含空白也相同 |
| `exists_selected_W_row_uniform_mesh_budget` | 逐字一致，含空白也相同 |
| `exists_actual_outerSigma_uniform_rank_mesh_W` | 逐字一致，含空白也相同 |

第一定理仅把两处 `exact_mod_cast` 改为显式 `Rat.cast_le` / `Rat.cast_lt` 和定向 `simpa`，分别处理原 residual 上界及正性的有理数到实数转换。第二定理仅用 `linarith` 证明同一 `r + 2 ≤ R + 2`，替换原 `add_le_add_right` 的 elaboration。第三定理的证明体未变，仍直接调用两个 C7 供应者与 C6 的 `actual_outerSigma_fixed_rank_mesh_W`。状态注释改为指向单独验收检查点；它不是数学声明。

原先选定 mesh 再量化所有 `N` 的顺序、同一 retained support、原 rankBound、原 prefix/endpoint/xi/A 条件及 C6 完整结论全部保留。没有新增调用者假设，没有改变符号、β、smooth 权、阶乘、`Squarefree` 或 `retainedRoughTest`。

## 回放脚本的有限变动

`work7/replay.py` 相对原候选仅新增一段：在新输出目录的 `lib/ImbalancedChen` 下，创建指向现有 C6 namespace 条目的软链接，并记录链接数量。它先拒绝把 C7 自身的 `.olean/.ilean` 当作旧依赖链接；目标输出目录仍要求全新。链接目标使用现有条目的真实路径，不写入旧对象，也不调用旧模块的编译命令。

其余命令序列不变：严格编译仅以 `P5OriginalWUniformRankMesh.lean` 为输出目标，随后运行现有 audit、实际解析检查及目标 kernel 检查。该修复解决新 namespace 目录遮蔽后续 C6 导入的问题；没有增加旧模块重建或全项目构建。实际对象身份与来源绑定由本轮独立绑定回执记录。

## 验收与计数口径

- 源码仍为 **3 个公开局部必要声明**：1 个主消费者、2 个所需供应者；无新增顶层定义、私有 helper、axiom、sorry、admit、native_decide 或 unsafe。
- 本轮三项声明的 strict / audit / kernel 验收以同一最终源码 SHA 的正式回执为准；本文件记录的是独立范围比较，不重复运行或冒充编译任务。
- 可计为 **3 个局部必要祖先声明验收**；新增原 F 公式闭合 **0**，新增 S1 终端闭合 **0**。
- all-rank 求和、total scalar norm、全 prefix/policy 覆盖、wall/SW/PP/density 与实际 `h₁₀₁₁` 等未在本次修改中增加或宣告闭合。

本复核未修改证明、编译脚本或 Git，也未提交新的编译任务。
