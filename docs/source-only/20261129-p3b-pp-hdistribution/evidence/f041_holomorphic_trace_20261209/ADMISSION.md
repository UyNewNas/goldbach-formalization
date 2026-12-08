# B / S01–S03 同一实际 H 行的 trace 归一化：准入

基线 `768f10dc36e35f867126a65f79ebd53581226883`，原授权 B 分支，
日期 2026-12-09，S1 b=3/4；S2 冻结。

## 原目标与消费者

冻结 `analytic-appendix.tex` 的 `app:classical`、`ana:regular-norm`
规定同一全纯 printed 行、两 observing cusp 与 H 测度 `1/(2*pi)`。
前轮已支付该行的有限 cutoff packet。尚缺它与既有原 Petersson
`basisTerm` / `holSpectrum` 的实际 trace 同族身份。

直接消费者为原 `sourceTrace` 的 H weighted-norm summability 和 H 谱和，
随后是已验收 `termwise_trace`、`actual_packet_trace` 与原 F041 入口。
当前 H 原子是 `regularAtom`，true 行取物理 mark m，false 共轭行取 n。
原 `basisTerm` 参数顺序必须是 `N n m.natAbs`。

精确新目标：在前轮同一个 `HolomorphicIndex`、`holomorphicWeight`、
`holomorphicRow` 上，证明正号原 H 原子乘 `1/(2*pi)` 等于原
`basisTerm N n m`，负号为零。若精确缓存恢复门槛通过，直接复用原
`holomorphic_absolute`，得到该同一 sigma 标签族的 weighted-norm
Summable 和 weighted tsum = 正号原 holSpectrum／负号零。
生产主定理不接受 hSource、fulltrace、自由行匹配、目标能量界或额外可和性。

真实私有应用将消费新 H 两项，继续显式保留原 M 可和性、连续谱可积性和
原 native 几何 trace 等式，构造原 sourceTrace 并调用原 termwise_trace。
这些其余原输入没有由本轮证明。完整 trace／ClassicalInputs／F041 根仍开放。

## 复用和剩余成本

| 方案 | 已付供应和缺口 | 决策 |
| --- | --- | --- |
| 直接复用 canonical H 测度模块 | 上轮 strict/kernel、完整闭包及四对象归档已接受；实际 H 行直接沿用 | 采用，不重编 |
| 复用现成 holomorphic_absolute | 当前固定源码已证明完整 sigma 标签逐项范数可和；可直接支付重排前提 | 优先采用，须先查对象／依赖可恢复性 |
| 复用 weighted_petersson 的 grouped 范数可和 | 只控制每权基和的范数，不蕴含完整标签绝对可和 | 不作为替代 |
| 重建无限谱收敛或外部 Petersson 本体 | 已有确切供应，重复证明且扩大工作 | 不采用 |
| 恢复历史 PrintedHolomorphicRegularNorm 整链 | 当前生产入口未含该历史模块；只需原 private scale_sq 的短计算 | 只复用必要证明片段，不恢复 general sieve 链 |

当前父 overlay 缺 WeightedPetersson、ProjectionMarks、WeightSum 和 B15Absolute。
一次精确对象名查找已定位前两者的历史实际对象，两个副本哈希相同。
下一步只核当前源码身份、历史对象和直接依赖；不启动大范围重编。
完整求和根选 WeightSum，不引入 B15Absolute wrapper。若必要恢复变成
大规模链，则本轮收至上述原两 cusp 逐原子身份，保持全谱求和缺口开放。
未知恢复／编译成本保持未知，以实测作决定。

### 缓存门槛实查决定

按当前源码 blob 核对的完整缺失 import 子图已收敛：恰有 26 个历史
实际 `.olean` 可复用，共 11,673,464 字节；26 个对应源码均匹配当前
`768f10d` 的 Git blob，递归 import 边界的缺失项为零，详见
`CACHE_RECOVERY_BINDINGS.json`。保留父缓存原优先级，不替换其已经
接受的 Petersson space / pretrace 对象，不复制整个 214 模块历史库。

只恢复下列四个当前原字节模块：`Part3OriginalPeterssonHighStrip`、
`Part3OriginalHighStripFourierMass`、`Part3OriginalHolomorphicBasisMass`、
`Part3OriginalHolomorphicWeightSum`。这四项是已有绝对可和供应的必要
对象恢复，不是新的数学证明范围；不更改它们的当前源码。
本轮采用完整 H weighted summability / holSpectrum 绑定目标。
若这些固定模块的兼容性需要另扩旧库或修改其数学证明，则停止该方向，
回到已准入的同族逐原子身份。历史缓存必须保留源码／对象绑定并作独立
kernel 验证，不能仅由相邻源码存在推定编译身份。

现成项目声明已经覆盖非平凡绝对可和；Mathlib 覆盖 Gamma 的自然数取值、
sigma tsum 和 sum-Dirac。PaperLib 复用门槛据现成精确供应停止外搜，
不迁移上游、不升级 Lean/Mathlib，也不形式化登记的外部定理本体。

## 验收与停止点

一个新生产模块、一个私有实际应用；必要原字节恢复若发生，单独登记，
不计新增数学。严格编译、独立 leanchecker、完整 type/value 闭包与
实际 value-only 消费路径、源／对象身份、真实对象归档和新目录恢复。
同根失败两次即诊断，最多三个不同证明方向；不以多包装器或假设换 PASS。

完整 H 经典实例、Maass、最终统一 CR、完整 S03/F041/F043/hUpper/S1
及数值覆盖仍 OPEN／增量 0；原八字段与外部登记保持原字节。
