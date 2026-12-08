# 原 S03 离散 packet：实际 oldspace 绑定的有界核对

日期：2026-12-09（Asia/Shanghai）。本轮基线：
`65b04d3f9cbd0ac8997a727aa02c3b760a91864b`，
分支 `codex/line-b-m001-actual-s1-20261201`。

## 本轮结果和证据等级

本轮只核对原 F041 / S03 剩余 Maass＋全纯离散 packet 的直接复用入口。
三项各六源的有界审查共覆盖 **16 个不同 Lean 源文件**。结论是：在这些源中，
尚未定位到把原消费者的同一谱基、同一 Fourier 行与已登记 ABL oldspace
结论接通的可调用供应者。该缺口记为
`BLOCKED_AT_ACTUAL_OLDSPACE_BINDING`，不作全仓不存在供应者的断言。

**本轮新增 Lean 证明、严格编译、独立 kernel 回放、必要祖先闭合、数值覆盖、
完整 F041/F043/hUpper/S1 闭合均为 0。** 没有修改 Lean 源码、八字段
`ClassicalInputs`、原外部输入登记、谱族、相位、系数、策略或 cutoff。
前轮[原连续 packet 验收](../f041_continuous_packet_20261208/README.md)
继续有效，本轮没有重复计数或宣称 fresh replay。

本轮修正的是后续任务定位：**实际全纯 Petersson 空间、完整正交基和 Fourier
Gram 已有源实现，不能把它们重新列作必须重建的全局谱对象。** 历史源码存在
与当前实际消费者中的编译验收分别记录，不据此升级任何历史模块状态。

## 原目标与真实消费者

令 `LA`、`L1` 是原 `dephase` 下、同一个任意有限 `J` 和同一系数 `b` 的
乘 A 与未乘 A 的谱行。仍未支付的离散前提为

\[
\int_{C_V}\|L_A(v)\|^2\,d\mu_D(v)
\le C_R(zA)^\delta A^{7/32}
\int_{C_V}\|L_1(v)\|^2\,d\mu_D(v).
\]

这里 `μD = regularDiscreteMeasure`，保留原 Maass `1/cosh(πt)`、全纯
`1/(2π)`、原高度和截断。原量词为 `z > 0`、`s = ±1`、`V ≥ 1`、`A > 0`、
`A.Coprime z`，以及 `n ∈ J → n > 0 ∧ n.Coprime A`；常数先于全部这些数据选择。
不添加 dyadic、squarefree、有限基截断或 `J.card` 条件。

实际消费链已经存在：

1. 私有应用 `checked_f041_from_discrete_packet_and_classical_bounds` 的
   `hDiscretePacket`；
2. 已验收 `ImbalancedChen.Part3.M001.F041Drappeau20261203.regularPacket_of_discrete`；
3. 原 `ClassicalInputs.regularPacket`；
4. 原 `f041RestrictedMedium_of_classical_spectral_inputs`。

当前应用的 `M/H/t/k/RM/RH` 仍含泛型参数。原谱族的真实绑定必须实际到达这条
消费链；给另一个任意谱族证明条件式不能解除该前提。

## 已有内容与准确限制

| 已核供应 | 可复用的实际内容 | 本轮识别的限制 |
|---|---|---|
| 已验收连续 packet 与测度拼装 | 同一 `printedR`、完整 cusp 族、两符号；有限 packet 可积性和原正测度合并 | 仍显式接收 M/H 离散相对能量界 |
| 已验收 Maass Fourier 应用 | 同一原商空间代表、basis、PDE 推出全正高度 Fourier 行，接入原 B15 | 没有把该 basis 识别为所需 Hecke / oldspace 谱基 |
| 历史物理 Hecke、PDE 保持、全频 Fourier 转移 | 实际函数上的交换、正则性和精确系数恒等式 | 不自动给出同一原 basis 的 Hecke eigenrelation 和统一界 |
| 实际全纯 q-expansion、完整 basis 和 Gram | `holomorphicRho/holomorphicR`、`formsBasis`、`full_basis_product`、`Rvector_evaluates` | 尚缺这些实际形式上的 ABL coprime oldspace 应用绑定 |
| 历史 printed holomorphic 规范与 Fricke 等距 | 原完整权重索引、`printedCoeff`、`1/(2π)` 二次型转换和原范数 | 横向 Parseval / strip mass / 绝对筛界不提供 S03 相对 packet 界 |
| `divisor_pow_subpower` | 在 `δ > 0` 时直接支付 `d(z)^3` 与 `d(A)^2` | 不产生缺失的 oldspace / Fourier 绑定；无需重证约数吸收 |

逐项源身份与精确声明见 [Maass 核对](MAASS_REUSE_REVIEW.md)、
[全纯核对](HOLOMORPHIC_REUSE_REVIEW.md)、[原消费者核对](S03_CONSUMER_REVIEW.md)
及 [SOURCE_BINDINGS.json](SOURCE_BINDINGS.json)。

## 剩余的同一实际数据绑定

对每个原 Maass / 全纯 oldspace，下一次实施有限范数比较前，应定位并实例化
已登记经典输入在同一实际函数上的下列数据与结论：

1. 完整有限正交归一基 `e_g`、归一化 dilation `f_d`，及实际展开
   `e_g = ∑ d, ξ_g(d) • f_d`。
2. 同一 cusp-one Fourier 泛函在这些向量上的值及线性关系，保留同一 `J,b,s`
   与原去相位。
3. 原 ABL 的 `K = 1` 适用域内 `LA(f_d) = λ_d(A) * L1(f_d)`，连同已登记的
   统一 ξ、Hecke multiplier 界。
4. 与当前 `M z` / `H z` 的实际指标对应、packet 内固定的 `t/k` 和原数量界。

原稿已核对的有限推导随后是

\[
\sum_g |L_A(e_g)|^2
\le D\!\left(\sum_{g,d}|\xi_g(d)|^2\right)\!\Lambda_A^2
\sum_g |L_1(e_g)|^2,
\]

再按原统一界及现成约数吸收支付
`Cξ² d(z)^3 d(A)^2 A^(7/32)`，沿同一非负谱权和 cutoff 传到离散积分。
这段稿内应用已有前轮源层推导；本轮没有把它重复计为新推导或 Lean 证明。

## 必须保留的三个区分

- 原 `regularSieve` 给绝对能量控制；S03 右侧是同一 reduced packet 的能量，
  可能发生行内相消，不能用绝对筛界替代。
- 原 `ClassicalInputs.gap` 是异常 Laplace 谱隙，不提供有限素位 Hecke
  multiplier 界。
- 离散约数吸收使用 `δ > 0`。原消费者的具体 δ 在原 `σ > 0, κ ≥ 0` 下满足；
  前轮连续谱结果的 `δ ≥ 0` 范围不自动扩大离散论证的适用域。

## 调度决定

`goldbach-fast-formalization` 的真实消费者准入和稿外本体边界要求保留上述
未付事实。依照用户“不扩大证明范围”的指令，本轮不恢复整套 Hecke 谱论，
不重证 ABL / Kim–Sarnak / Deligne，不新增假定目标范数界的记录或包装定理，
不转入 S04、S2 或改变原 F043 策略。

当前可确定的下一必要动作，是定位并实例化**原已登记输入在同一实际 oldspace
上的供应**。本轮的有界读取尚未找到该入口；实现成本未知，不以未绑定的有限
矩阵不等式制造闭合。原 `Above(H_N,D_N)` signed tail 及其余真实根前提保持原状态。

[TERMINAL_DELTA.json](TERMINAL_DELTA.json) 明确记录零闭合与前后相同的必要阻塞。
