# F041：真实非对角谱估计的优先级修正

日期：2026-12-09（Asia/Shanghai）。源码基线：
`7ef42e11f8095830c225e2c8d6f2f2815baeb7fd`，分支
`codex/line-b-m001-actual-s1-20261201`。

用户明确要求：“F041 更适合集中攻真实非对角谱估计，不该继续堆已解决的对角引理”。

本记录落实这一工作方向，属于只读复用核查和任务收束；不是新的数学证明、
外部输入或形式验收。停止当前 Maass oldspace 能量拼装候选及其后续编译、
审计和归档。候选最后严格编译失败，私有应用未编译，未进入已验收分支。
已有 `7ef42e11` regular packet 条件汇总及更早证据保持原状态。

## 1. 原目标与真实消费者

冻结稿 `analytic-appendix.tex` 的 `ana:spectral-polynomial` 和
`ana:returned-polynomial` 保持原样。当前原始非对角目标是原 signed
β、共同频率区间 I、原 mark、cusp-one 去相位与原几何 Kloosterman 和组成的
U(l) 的平方范数估计，不能换成独立对角能量或逐项绝对值和。

现有条件供应者：

- `ImbalancedChen.Part3.M001.f041ActualFullCusp_packet_estimate_of_native_classical_losses`，
  `ImbalancedChen/P3BM001ActualSquareE2W4NativeClassicalLosses.lean`，
  Git blob `1d705222b0407607485aea5509e95be03e3ffe2f`。
- 真实消费者 `ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs`，
  `ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean`，
  Git blob `3176576378d6e4c145794a96984889b78229c589`。
- 原跨 cusp trace 定义、正测度和 packet 接线在
  `ImbalancedChen/P3BM001ActualSquareE2W4DrappeauSignedTrace.lean`，
  Git blob `fcd1b015e6ca2bfed6361dead6adca27e8a36ced`。

现有条件谱多项式界无需再证明。它保留的真实谱输入才是当前工作重点。
已有实际 value 消费证据继续沿用；本次没有启动重复闭包审计。

## 2. 应集中处理的实际 cut

| 原输入 | 真正需要供给的内容 | 现有工作的边界 |
| --- | --- | --- |
| S01 `sourceTrace` 的最后等式 | 同一实际谱族、两原 cusp、正负 mark 与实际 spectralTest 下，geometry 等于正规谱积分加异常谱和 | 在原 S05/S08 前提下的绝对收敛、连续归一化、termwise/packet 转换已有；它们不推出几何 trace 等式 |
| S05 `regularSieve` | 同一实际 M/H/连续行、全部原复系数下的局部 MemLp 与统一平方能量界，保留原尺度因子 (zLV)^δ(V²+L/z) 与常数次序 | 对角能量、有限 Cauchy–Parseval 或任意 row 的条件定理不能供给它 |
| S06 `exceptionalFixed` | 原 cusp-one、两符号、同一异常标签与 max(1,z/L) 权的固定 level 界 | 既有 ABL 应用仍显式接收原固定 level 谱界 |
| S07 `exceptionalAverage` | 同一 infinity 谱行、全频率区间、共同相位和跨 level 的统一异常谱平均 | 共同区间补全及端点已付；全区间 Theorem J 数值界及实际谱绑定仍须供给 |

这是一组优先处理的缺口，不是原八字段的穷尽替代。原 gap、test、
regularPacket、exceptionalPacket 及其实际同族适用性仍按原合同保留。
F043 Above signed remainder 和其余 hUpper 前提也不由此关闭。

引用已登记的外部定理时继续复用其原结论并证明实际适用性；不重复形式化
外部谱理论本体，不把原 U(l) 估计或上述待证条件换名塞进新结构。

## 3. 本轮有界复用核查

核对原消费者与最可能的已存入口后，得到以下结论；这些是源码类型核查，
不是对整个仓库不存在供应者的全称断言。

- `original_cuspidal_trace` 给出 compact radial probes 加权的 cusp
  projection 内积恒等式；未直接给出当前 spectralTest 的全符号几何 trace。
- `f041B15_opposite_trace_of_maass_basis` 仍要求实际 HilbertBasis、
  hBasis、hFourier，并处理原负 mark block；不能充作全符号 S01。
- `original_chart_J_completion_pascadi` 把原 clipped 区间控到
  `pascadiJ / 4`。这个右端仍待 Theorem J 的真实数值界。
  再做相位、区间或有限 level 包装不解除该缺口。
- `f041ActualExceptional_packet_return_of_ABL_A` 仍接收
  hABL、hA、hFull；regular return 中的 hLSN、hLSM、hlow、hdecay 也仍显式。
  不能把消费这些前提的定理当成前提本身的供应者。
- 已存 Gaussian 几何非对角界有其同 cusp 正频 Gram 范围。
  未建立原跨 cusp、signed actual spectrum 的必要识别，不能直接当成
  当前 U(l)、S01 或 S05 的供应者；本轮不重做该已存估计。
  具体为 `ImbalancedChen/Part3OriginalRegularGaussianOffDiagonal.lean`
  的 `gaussian_off_diagonal`（blob `9fd445dd8224c042d9b568f186015f82f49d435c`），
  以及 `ImbalancedChen/Part3OriginalRegularGaussianEnergyBound.lean`
  的 `energy_bound`（blob `8e3f48a93323d3653a0c0d6f131262c7e2c16934`）。

原已存 trace/gap 应用审计已说明：Drappeau 变换后的公式没有另一个独立
对角项，即使 z=1、同号 m=n 也不再添加或扣除 δ 项。
此结论继续复用，不再据此创建“对角处理”任务。

## 4. 准入与实际结果

后续候选必须指向上述原始非对角量，并实质减少同一实际谱族上的一个未付
前提；必须使用原 signed β、共同 I、mark、权、截断、相位及统一常数。
若只改名假设、复述 Cauchy、做已付重索引或无实际消费者的辅助估计，则不准入。

| Terminal delta | 本次方向修正 |
| --- | --- |
| 活动阶段/root | 主线 B；S1 b=3/4；原 F041/F043 → hUpper |
| 目标 | 原真实非对角谱估计的未付输入 |
| 复用 | 原条件谱多项式、原 F041 consumer、既有条件 trace 收敛与区间/相位证据 |
| 前提集合变化 | 本次没有解除上述谱输入 |
| 新 Lean 源或目标编译 | 0 / 0 |
| 新 kernel / 必要祖先 / 数值覆盖 | 0 / 0 / 0 |
| F041 / F043 / S1 新闭合 | 0 / 0 / 0 |
| 暂停候选 | Maass oldspace 能量拼装；未验收、未提交 |
| 下一不可替代动作 | 在原外部边界内，找到或完成同一实际谱族的跨 cusp trace 或 S05–S07 实际谱估计适用性；不能以对角辅助工作抵充 |

原 `B_EXTERNAL_INPUTS.json`、八字段源、冻结公式与 S2 保持字节不变。
此次提交只更新工作优先级及边界记录，没有宣称新证明。


## 同日续轮：实际对象查询与 Gaussian 整段下界诊断

在固定头 fb3d2dd5814c01de2dafbf3f63514830ce0c8639 上，已实际检查最近验收环境的 28 个 LEAN_PATH 目录；所查 canonical eigenbasis 供应链未找到可复用对象。对原 δ=0 未截断物理探针，进一步得到 W_K(t)≤π³t coth(πt)，t=0 的值为 π²，排除了整个累计谱截断上统一 cK 下界的这一具体捷径。此结果不否定原 F041/S05、谱壳或其他探针方案，也未识别该标量权与 limitEnergy。

新原 F、必要证明祖先、Lean 编译和内核验收均为 0；原八字段及外部边界不变。

[精确推导、对象查询与可复现核查](../f041_offdiagonal_binding_20261209/README.md)
