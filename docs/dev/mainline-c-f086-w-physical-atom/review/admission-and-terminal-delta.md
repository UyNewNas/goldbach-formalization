# C4 准入与终端进度差异

## 准入与验收

本轮仅增加 `P5OriginalWPhysicalAtomNormalization.lean`：**1 个模块、3 个公开定理、4 个私有辅助定理、无新定义**。冻结公式锁、原稿公式及稿外输入边界保持不变。

源码 SHA-256：`b2e56afc6827e8c47b7d14f534109b1f2b52feb59a4484f4321b5264e1042e54`。

最终严格编译、3 个公开定理的公理审计及独立 `leanchecker` 均已真实 PASS。验收任务：`8eb8c136e37d442c8dae7cdf70bc3c26`。

- 公理审计 SHA-256：`9f69d24070b6a94e9ff69340e3afaceca937526f76b2eac9d9e954ae0f92a93e`。
- kernel 记录 SHA-256：`27d64ba891a54a378497bee58112eb8d7ef20f5c46e5623dafa44ab5b185590a`。

以上验收状态及记录标识由主验收任务回传；本说明仅汇总既有源码审查和验收证据，未另行启动工具链。

## 确切的 before / after

| 阶段 | 已有／本轮目标 |
| --- | --- |
| C3 已验收 | 同一个 raw fixed W Cartesian atom 带原 rough-tail retention filter、原 `(-1)^r/M_res`、common β、smooth G 和完整模数 Squarefree，等于带 `retainedRoughTest` 的三组卷积。尚未将 raw tuple multiplicity 接到原实际 σ 值。 |
| C4 本轮新增 | 原 rough word 的平方自由产品 fibre 恰有 `M_res=∏_I m_I!` 个成员；消去该原 normalization 后，每个固定 prefix/small factor 下的原 retained d 恰计一次；该有限和逐项绑定为**同一 selected-row 的 literal outerSigma**，并由 C3 同一个三组卷积消费。 |

三个公开定理分别是 `rough_fine_word_squarefree_coefficient`、`retained_whole_slots_eq_physical_atom`、`actual_outerSigma_fixed_atom_W`。最后一条直接出现已有 `outerSigma`，且仍限制于当前固定 rough label word 的产品 image `DR`；没有把它替换为新系数定义，也没有宣称所有 `DR` 已覆盖原 rough support。

## 原公式及支撑保持

同一 selected `j` 贯穿 `boxPolicy`、`gridBox`、rowZ、rowD、`cap=ceil Z`、`w=N^(nu*epsilon²)` 与 `betaLevel=N^(nu*epsilon)`。原 hsep、强 Z cutoff、hdis、htrace 和 common-parameter 条件保留。

μ 归一化调用的 outside 参数为 **1**，只对 rough d 使用 μ；内部 rank 等式同时对齐 `(-1)^rank(d)` 与同一 β 的奇偶选择。原 residual factorial 只规范 rough slots，四个 prefix occurrences 不增加阶乘，三个原 group factorials 保持原位。完整模数 Squarefree 在 F/Fret 两端保留，原 retained support、四 smooth factors、零 β 及 rank 0 均未被额外前提排除。

## 最小复用选择

沿 C3 现有依赖复用精确 disjoint-label μ fibre theorem，并对旧 W 的 private `groupBlocks` 证明模式作局部接口适配。这样无需迁移另外两个尚无当前兼容绑定的缓存对象。计数、permutation 和 factorial 基础属于既有数学复用；本轮新增进展是它们对**原 retained d 与实际 outerSigma 固定 atom**的具体消费，不重复记作新组合数学。

## 终端差异：仍为 0

仍开放：整个 rank/label atom family 的唯一对应、去重与覆盖；crossing/order/rough-wall 的全族覆盖和预算；同一实际系数上的 analytic SW、signed PP、density/fallback 绑定；h₁₀₁₁ 与最终下界。这些既有缺口未被新增为更广的证明任务。

**本轮 F/S1 terminal closure 增量均为 0；完整 F086 与解析终端没有因此闭合。** 本轮验收只记固定 atom 的实际系数归一化与消费连接。
