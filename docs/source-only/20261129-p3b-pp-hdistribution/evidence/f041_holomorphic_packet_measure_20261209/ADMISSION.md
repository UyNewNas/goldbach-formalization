# B / S03 原全纯原子测度与有限截断 packet：准入

基线 `664bea4ff50795021dd9a25bc450833a406ba07b`，日期 2026-12-09，
S1 b=3/4；保留原 F041/F043 共用路线，S2 冻结。

## 目标、源与真实消费者

原 `P3BM001ActualMediumClassicalSpectralReturn.ClassicalInputs.regularPacket`
在同一 `Index z M H`、`regularHeight t k`、`signedRow`、`dephase` 和
`regularMeasure` 上陈述。原 H 分量恰为
`Measure.sum (fun h => ENNReal.ofReal (1/(2*pi)) • dirac (.inr (.inl h)))`。
既有 `regularPacket_of_discrete` 保留 M+H 整体比较；本轮只支付其中的原
canonical 全纯分量及其必要测度转换，Maass 和最终 CR 仍保留。

稿内依据：既有 `PACKET_APPLICATIONS.md` 第 2 节的负频率全纯零延拓，
第 4 节的相同非负谱权与相同高度截断下求和。当前真正全纯谱入口
`OriginalHolomorphicWeightSum20261112.holSpectrum` 已使用字面
`Σ j : ℕ, BasisIndex N (j+1)`、完整 `formsBasis` 与原两 cusp `frameR`。
本轮实际 H 索引只复用这个同一 sigma family；printed 行按当前实际
`originalFrame` 和 `sieveCoeff` 定义，cusp-one 分支接已验收
`printedCoeffMap`，不提供自由行匹配前提。

精确目标：原 H 原子测度在 `|k-1|≤V` 上的 packet 积分等于
`1/(2*pi)` 乘以所有 `|2j+1|≤V` 的完整基 packet 平方能量有限和；
据已验收 `holomorphic_formsBasis_packet_le` 得到同一损失
`Xi^2*d(N)^3*d(A)^2` 的全截断正号比较，负号两侧原行均为零。
同一 Xi 位于所有 packet 和权重之前；原低层经典几何、展开及 Hecke/ABL
事实继续显式保留。目标能量界、可积性和求和身份都须内部证明。

## 复用与成本决定

| 路线 | 已付工作 / 尚缺成本 | 决定 |
| --- | --- | --- |
| 复用固定权实际完整基比较 | 上轮 strict/kernel 2/2、完整闭包、14 value 路径及对象归档已接受；仅新测度/截断汇总与真实应用未付 | 采用 |
| 恢复历史 PrintedHolomorphicRegularNorm 及 general regular-sieve 链 | 当前生产索引无该模块；旧 printed_cumulative_eq 也没有原 H 原子积分接口；引入更多依赖恢复且仍缺本目标 | 不采用 |
| 重建全权无限谱收敛 | 原高度截断只含有限多权，每权基有限；本目标不需要新的无限谱收敛估计 | 不采用 |
| 另建全纯谱或假设完整 H 能量界 | 不匹配同一原对象或直接输入目标结论 | 拒绝 |

分类为一个必要稿内测度汇总/实际身份步骤。优先沿用现成 Mathlib 的
sum-Dirac、restriction、有限支持求和和积分定理；不重证这些一般定理。
工程预算为一个新生产模块、一个私有原应用；旧依赖重编预期 0。
精确编译和内核成本未知，以本轮实测为准。沿用已验证归档/恢复脚本，
不另建缓存工具。

## 验收和停止信号

先做一次限定 API 与父缓存身份检查；再严格编译新模块和实际应用，
独立 leanchecker、完整 type/value 闭包、实际 value-only 消费路径核验，
归档真实对象并在新目录恢复。父缓存只读。两个同类根失败后重新评估，
最多三个不同候选方向；若原 H 身份需要更多未经许可数学则精确保留缺口。

完整 H 经典实例、原 trace 全谱绑定、Maass、最终统一 CR、S03/F041、
F043 Above signed tail、hUpper、S1 和数值覆盖不得因本局部步骤改为闭合。
不更改原八字段和外部登记；无 new axiom/sorry/admit/native_decide/unsafe。
