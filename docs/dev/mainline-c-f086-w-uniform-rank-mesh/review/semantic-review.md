# C7 SOURCE_ONLY 候选只读语义审查

## 对象与结论

- 源文件：`work7/src/ImbalancedChen/P5OriginalWUniformRankMesh.lean`。
- 本次读取 SHA-256：`4680201aa9c82d7d2d62d0240987dedffbaffcb48501f4f93ad5da3102def043`。
- 246 行，1 个 import，3 个公开定理，0 个新顶层定义，0 个 private helper。
- 原消费者：固定 C HEAD `7b1e17c71f6ba93bd84c31d7493e6a0a621e9e66` 上的 C6；其 SHA-256 `6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a` 已读回核对。

**源码级数学与范围审查：PASS。** 没有发现阻止以明确 `SOURCE_ONLY / UNCOMPILED / ZERO NEW FORMAL CREDIT` 状态保存的数学问题。本报告不构成 Lean elaboration、编译、公理、kernel、实际 type/value DAG 或缓存验收；这些仍未执行。

## 1. 实际 rank 界

`selected_W_row_retained_rank_le` 保持同一个原 selected W row 的 `rowD`、`rowZ`、`ceil rowZ`、`w=N^(nu*epsilon²)` 与 `ordinaryRetainOdd` 支持。没有假设 padded prefix 属于真实 `tuples`，没有要求调用者提供 rank 上界、full Dwell、非零 β 或非零 outerSigma。

源码先由原 W certificate 的 `rational_parameters` 得正 residual 和 δ；由原 W 的 `capLower=153/256−3B.hi2/8`、原 grid 正性和 `Tplus_eq_sum` 得 `physicalResidual≤5/8`。这一步使用原参数，未改变物理 level 或 support。

然后 `canonicalSlots_original_upper_gates` 的严格总积界经 `canonicalSlots_prod` 给 `(d:ℝ)<L`，`retained_pow_primeFactors_card_le` 给 `N^(rho*card)≤d`。原 `N>1` 与 `rho>0` 允许 rpow 比较和 floor 转换，结论正好是现有 `OriginalPresievedRoughRank.rankBound nu epsilon`。`d=1`/rank=0 不被排除。

## 2. N 前的共同 mesh

`exists_selected_W_row_uniform_mesh_budget` 的参数中没有 N。原 `epsilonBudget` 与 `cutoffMin_le_cell` 给 `rho≤zeta`，故 step 非负。`tendsto_logPrimeMeshStep` 在固定 rho/zeta 上选取小于 `delta/(R+2)` 的 step；`R+2>0` 允许乘回预算。对 `r≤R`，乘以同一个非负 step 得 C6 的精确 `hmesh`。

这条推导不依赖 strict `rho<zeta`，保留等端点情形；没有要求 mesh 正整数，也没有引入任意 caller cutoff 假设。原稿“先选 J，再选 mesh，之后 N 趋无穷”的量词次序保持。

## 3. C6 的直接源码消费

`exists_actual_outerSigma_uniform_rank_mesh_W` 在固定行和 beta 参数后先量化 `∃ mesh`，然后才是 `∀ N`、`∀ r≤R`、prefix 端点、A 和 smooth 参数。实际 retained support 的 rank 界作为同一结论中的第一项得到供应；第二项明确调用 C6，并用上述共同 mesh budget 填入 `hmesh`。

已对第三定理的完整 `let B := ...` 到结论，与固定 C6 源码做逐空白归一化比较，**完全一致**。原 `(-1)^r`、rank-parity beta、smooth 权、residual 阶乘分母、三组外置阶乘、原 `outerCells`、literal `outerSigma` 均保持。右端 `Fret` 仍同时保留完整模数的 `Squarefree` 和 `retainedRoughTest`。

源码层面的关键调用为：

1. 最终消费者调用 `exists_selected_W_row_uniform_mesh_budget`。
2. 最终消费者调用 `selected_W_row_retained_rank_le`。
3. 最终消费者调用原 `actual_outerSigma_fixed_rank_mesh_W`。

以上仅为读取 proof source 的结论；没有把它称为已经检查的 Lean proof-value 边。

## 4. 未扩大与未验收部分

本轮只消除 C6 对实际 rank 的逐次 mesh 选择前提，没有合并所有 ranks 的物理总和，也没有证明有限家族 total absolute scalar norm。所有 prefix 的原分离/端点条件与 `1≤A≤N^(1/3)` 仍完整存在；没有把参数化结论当作真实 prefix/policy 全族覆盖证明。

没有去掉 global squarefree 或 retained rough gate；没有完成 collision、wall budgets、SW、PP、density 或 `h₁₀₁₁`。完整 F086/S1 终端闭合增量为 0；本轮新 verified ancestor 增量也为 0，因为 C7 尚未运行 Lean。

C6 旧 strict/audit/kernel 记录保持原状态，其对象归档与恢复仍未确认。C7 候选没有被用于提升任何编译对象、缓存、Release 或生产 DAG 的验收状态。

若之后源码字节改变，应对新 SHA 重做相应源级核对；至少要在可用固定工具链中通过严格编译、公理审计、目标 kernel 与源/对象绑定，才能把候选升级为形式化验收。

本次只读源码和已恢复原供应者，并写本审查文件；未编辑 Lean、运行编译或操作 GitHub。
