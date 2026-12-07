# F029 / F031 实现完整性核对与 F029 局部补项

日期：2026-12-07。活动目标仍为主线 A、第一阶段 b=3/4；不扩展冻结稿证明范围。

- 审查源码：`UyNewNas/goldbach-formalization`，`codex/p1a-line-a-20261130@58ec28b712a02afbd224ffddbe503225c525b0d8`。
- 公式锁：`short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的 `docs/FORMULA_LOCK_1106.md` 和 `docs/FORMULA_SUPPLIER_MAP.tsv`。
- 原稿：`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`。
- 本轮的源码、编译与未验收边界分别记录；**新增闭合 F 公式 0，新增数值覆盖 0**。

## 1. 核对结论

| 对象 | 本轮核对到的实现状态 | 验收状态 |
| --- | --- | --- |
| F029 原有 SavedSixth 实际链 | 已有父盒残差界、正部、整盒离散下界、实际父策略与增益候选；但所查调用链未单独给出冻结式保留实际坐标乘积的点态供应者 | 不能据此勾选冻结原式已完整验收；已有字段读取验收不能代替积分/策略验收 |
| F029 本轮局部补项 | 在同一生产模块补出精确点态表达式及两个必要比较，原消费者真实经过它，原 API 不变 | 实际生产模块仍为未整体验收候选；隔离算术验证另记 |
| F031 原路线 | **已有完整候选源码**，从实际四项到原定向端点均有 proof body，终端不把所需积分上界留给调用者 | **完整编译/有限计算/内核与依赖验收未完成**，F031 保持 OPEN |
| F031 cross2048 / local512 新路线 | 完整域精确数值筛查已做；可复用原证明，但粗查询/局部和等 Lean 适配仍未完成 | 不能标成完整实现仅待验收，也不能回退原路线已有源码 |

这里“完整候选源码”只表示已写出到目标的候选证明链，不保证所有证明体能编译或有限判断为真。未编译候选仍可能需要修复。旧 supplier map 的 S01/S02 指针过粗，不能单独作为当前源码完整性的判断。

## 2. F029：实际已有的内容与最小补项

[冻结原文](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex) 的 `sv:sixth-lower` 为

\[
\frac{4(M-U_5)_+}{R_oR_n\prod_{j=1}^{6}t_j}.
\]

原稿要求整个区域上的合法残差上界；动作只在正 gap 区域改变 cap。现成 `P4AOriginalSavedSixthBank.Facts.oldBound/newBound` 与 `P4AOriginalSavedSixthIntegral.residual_ceiling` 已实现这些整盒界。`oldBound` 的“所有旧面或一个新面”分支对应原稿中最小值的上界，不能误列为缺失数学。

原 [P4AOriginalSavedSixthIntegral.lean](https://github.com/UyNewNas/goldbach-formalization/blob/58ec28b712a02afbd224ffddbe503225c525b0d8/ImbalancedChen/P4AOriginalSavedSixthIntegral.lean) 的 `rowTest` 使用 `∏ upperQ`。这是从点态式进一步得到的整盒离散下界，不能反向当成较强的 `∏ t_j` 原式。

本轮只在该原文件增加：

- `pointwiseLower`：保留 `max 0 (gap i t)`、同一 `oldResidual/newResidual` 与实际 `∏ j, t j`。
- `rowTest_le_pointwiseLower`：从同一盒内坐标正性和 `∏ t_j ≤ ∏ upperQ_j`，连接已有行测试。
- `pointwiseLower_le_actual_ordinary`：复用已有 `residual_ceiling`，在原 `hstrict`、`hparent`、`hres` 条件下连接实际普通有理增益。

已有 `rowTest_le_actual_ordinary` 的完整类型、名称和参数不变，其证明改为上述两步的传递组合：

\[
\mathrm{rowTest}\le
\frac{4(M-U_5)_+}{R_oR_n\prod t_j}
\le
\frac{4(M-L)}{(L-S_6)(M-S_6)\prod t_j}.
\]

直接消费者仍为 [P4AOriginalSavedSixthActualGain.exists_test_lower](https://github.com/UyNewNas/goldbach-formalization/blob/58ec28b712a02afbd224ffddbe503225c525b0d8/ImbalancedChen/P4AOriginalSavedSixthActualGain.lean)。实际父 cap 来自 `OwnCaps.on_positive/raw_parent_upper`，非正或域外分支仍由既有 `off_source` 处理；没有把任意有符号差设为非负。

此补项仅显式补出当前实际 SavedSixth 消费链中的冻结点态层，不宣称所有六层家族、全部档案或最终策略已统一验收。原 632104 行、309 个有限 Facts 块、数据、网格、父盒、owner 和策略都没有修改或运行。

## 3. F031：原完整候选与新优化路线分别记账

真正的四项候选终端是 [P4AOriginalFourPositiveEndpoints.actual_positive_four_le_original](https://github.com/UyNewNas/goldbach-formalization/blob/58ec28b712a02afbd224ffddbe503225c525b0d8/ImbalancedChen/P4AOriginalFourPositiveEndpoints.lean)：

```lean
actualPositiveFour ≤ ∑ i, currentUpperEighteenPositive i
```

其源码没有额外数值端点假设。紧区项调用 `actual_compact_third_le_original_slot`，再消费 [WholeFunctionalEndpoint.original_compact_le_historical_upper](https://github.com/UyNewNas/goldbach-formalization/blob/58ec28b712a02afbd224ffddbe503225c525b0d8/ImbalancedChen/P2OriginalCompactWholeFunctionalEndpoint.lean)。完整森林解析正确性已经写成供应者，并在此用实际 `originalRun.state.forest` 实例化。

决定性未验收叶子是 [CachedEndpointCandidate.cachedHistoricalEndpointCheck_candidate](https://github.com/UyNewNas/goldbach-formalization/blob/58ec28b712a02afbd224ffddbe503225c525b0d8/ImbalancedChen/P2OriginalCompactCachedEndpointCandidate.lean)：

```lean
theorem cachedHistoricalEndpointCheck_candidate :
    cachedHistoricalEndpointCheck = true := by
  rfl
```

这是明确标为 UNEVALUATED 的闭合有限证明尝试，涉及原两百万次分裂与 2000021 个完整终端叶；不是已验收结果，也不是只有一个空的目标假设。旧中间模块 `actualPositiveFour_le_certified_costs_add_actual_compact` 只显示“三项 + 实际紧区项”，不能据此忽略后续已经写出的完整候选终端。

应分别保留以下证据：

- 原 Q80 表 163840 个动态节点、640 块已验收，常数前缀另有 32769 节点；这不是 primitive 积分覆盖。
- 冻结四项上界的精确标量求和已有验收；这不是未验收实际紧区积分的上界证明。
- 原森林的 768 个唯一叶、14 个完整根是所引历史 checkpoint 的部分覆盖，不声称这是所有后续 checkpoint 的实时总数。
- 最新网格复评记录的 primitive 9216/163840 区间是另一对象；本轮没有增加覆盖。

来源：[全点表与标量验收](../F031Q80NumericBlocks/FULL_TABLE_ACCEPTANCE.md)、[原森林部分验收](../F031OriginalForestUpper/README.md)、[网格必要性复评](../F031GridReassessment20261207/README.md)。

新 cross2048/local512 方案的查询定义、索引和相应 soundness/实际叶适配尚待完成，不能因为原路线源码完整就把新方案也标完整。G1–G4 的真实增益与同策略最终密度组合属于 F032/F037 等后续义务，不能拿这些缺口否定 F031 四项基础成本候选源码的完整性。

## 4. 本轮验证、范围与后续

`F029PointwiseArithmeticCheck.lean` 只验证新比较所用的实数有理不等式及其合成，所有需要从实际数据取得的正性和上下界仍显式列为参数。精确命令、工具链、输出、耗时、源码哈希和尝试结果见 `AUDIT.json`；其验收不冒充生产模块的编译或全依赖审计。

最终最小导入版本严格编译 exit 0（1.875 秒），独立 `leanchecker` exit 0（3.207 秒）。两条声明的公理审计均只有 `propext`、`Classical.choice`、`Quot.sound`。首个 `import Mathlib` 的宽导入尝试在 75 秒内未返回结果，已收窄到所需 Real/NormNum/Linarith/Ring 导入后通过；未扩容或启动任何大批数据任务。测试源码 SHA256 为 `515d32488669f4e1a14d538f745157795f77d6d665bdb62d83be95a6fa152dfd`。

当前 Slava `/workspace` 检查未找到 SavedSixthIntegral、Bank、CornerIntegral、OwnCaps、ActualGain 的编译对象；本轮未重建它们，也未启动 309 块、全森林或旧 primitive 的大批任务。静态审查确认旧 API 不变，未增加 axiom/sorry/admit/native_decide/unsafe，原文件改动块之前内容不变。

| 终端变化 | 本轮结果 |
| --- | --- |
| 实际工作 | 核对 F029/F031 实现状态，补出 F029 同一实际链的点态源码层 |
| 已解除的误判 | 旧索引不等于当前完整实现；离散下界不等于冻结点态式；原 F031 与优化候选须分开 |
| F029 新源码 | 原式点态函数、两个必要比较，原消费者复用；实际模块未整体验收 |
| F031 新源码/数值任务 | 无；复用已有完整候选与网格复评 |
| 新增有限覆盖 | 0 |
| 新闭合原 F / S1 终端 | 0 / 0 |
| 下一必要动作 | 按匹配证据核验 F029 实际模块；F031 沿既有复评，恢复已验收点表对象后有限验证粗查询与实际叶，再决定批量路线 |

源码完整性与验收状态都应绑定本记录的固定提交；未来有新代码或证据时按差异更新，不机械重做整轮审计。
