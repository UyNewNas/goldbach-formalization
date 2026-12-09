# F041 / S05 原三分量大筛应用：独立数学与消费者复核

日期：2026-12-09（Asia/Shanghai）。复核者：`/root/f041_source_audit`。

**结论：静态数学复核及实际消费者差异复核通过，未发现阻断问题。** 本文合并记录此前两次独立复核，并已按下列最终源码重新核对。所完成的是已登记 S05 三分量输入到原 `ClassicalInputs.regularSieve` 的条件应用；三项外部大筛、实际 M/E 谱族基础及原始 trace 身份仍为显式开放输入。

本复核没有运行 Lean、重放证明或进行 kernel 验收，不为编译、axiom 闭包或生产根闭合作证。父任务报告的 strict PASS 单列于文末。

## 1. 本次精确源码

本轮目录：`/workspace/scratch/721790cf63a9/b-f041-sieve-application-20261209/`。

| 文件 | 本次直接读取并计算的 SHA-256 |
| --- | --- |
| `Part3ActualRegularSieveApplication.lean` | `634224717e6c4387aefc1f55eb54dfad9858d4a06c9c47ed56c55b320d7ad6ce` |
| `Part3ActualContinuousCoefficientMeasurable.lean` | `c98d4ec8458229d64587142d34eddc81aa4a1ff8a3d5729c23fd5243b19ac457` |
| `SieveApplicationCheck.lean` | `bcce1ca2b0902ed8a76f4a9d13f07bb7ad217a078b32538dafbdbf6eb6b6753f` |

消费者逐项比较基准：`/workspace/scratch/3808fc60e21f/b-regular-packet/accepted/src/RegularPacketApplicationCheck.lean`。本次重新生成了该文件与 `SieveApplicationCheck.lean` 的完整文本差异。

原稿及合同锚点：

- 冻结稿 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，`paper/release-20261106/en/analytic-appendix.tex`，blob `7cf3bbb16cd8924565eb439e474e0674f04631da`；相应标签 `app:classical`、`ana:regular-norm`、`ana:regular-large-sieve`。
- 主线 B 比较基线 `UyNewNas/goldbach-formalization@80cf34446ed27ec335fb2ff7cf6e9a2370b5ea3e`。其 `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean`，blob `3176576378d6e4c145794a96984889b78229c589`，给出原 `ClassicalInputs` 八字段及 `f041RestrictedMedium_of_classical_spectral_inputs` 消费者。
- 已登记外部 S05 输入是 Drappeau Proposition 4.7 的 (4.23)–(4.25) 及 Pascadi Lemma H。前次复核已对照原登记和 Pascadi 原文；本次不修改外部输入登记、不展开这些定理的证明体。

## 2. 三个 raw 输入保持原数学对象

`regularSieve_of_classical_components` 的三项假设均在完整系数区间上量化任意 `a : ℕ → ℂ`，并共享在 level、cusp、sign、cutoff、区间及系数之前固定的常数 `C`。上界为

\[
C\left(K^2+L^{1+\delta}/z\right)
  \sum_{L<n\le 2L}|a_n|^2.
\]

| 新定义 | 与已登记原分量的对应及本次核对 |
| --- | --- |
| `classicalMaassEnergy` | 同一 `M/E,t,RM,lambda,RE` 的完整非负 Maass 能量。M 权重为 `1/cosh(πt)`；E 权重为 `1/cos(π tau(lambda)/2)`。E 项保留在输入中，证明仅通过非负性取出所需 M 子和；没有假设一个预先删去异常谱的更便捷输入。 |
| `classicalHolomorphicEnergy` | 使用原 canonical `HolomorphicIndex`、`holomorphicWeight`、`holomorphicRow`；原 Petersson/阶乘归一化已在 row 中，raw 截断为 `k ≤ K`。没有引入替代 H 族。 |
| `classicalContinuousEnergy` | 使用实际 `nativeR`、两种 `s = ±1`，对全部 `Parameters z.val` incoming cusps 求和后才施加统一上界。原 `1/cosh(πu)` 权重及 `[-K,K]` 积分保留。 |

这些假设不包含合并后的 `regularMeasure` 能量、局部 `MemLp`，也不包含目标的 `(zLV)^δ(V²+L/z)` 上界，因而不是把所求 `regularSieve` 改名为前提。

必要边界：对任意自由变量 `lambda`，`ENNReal.ofReal` 形式上给出非负权重；把它认作原经典异常谱项仍需要实际谱族及其谱参数范围。新应用没有构造该实际谱族，也没有借此声称所有自由 M/E 数据都满足外部原定理。此边界与父消费者保留的 M/E 前提一致。

Drappeau Proposition 4.7 的原范围是 `K ≥ 1`、`L ≥ 1/2`；Pascadi Lemma H 允许 `K,L ≥ 1/2`。新应用统一只索取 `K ≥ 1`、`L ≥ 1/2`，随后取 `K=V+1`、`V≥1`。这没有要求更强的原 cutoff 范围。有限的 cusp/sign/三分量常数可统一取最大值；新定理显式接收该统一常数，未在依赖于 level 或系数之后选择常数。本句的来源范围由根代理按原文复核作精确化，Lean 源码未改。

## 3. 原区间、截断及连续谱归一化

`classicalSieveInterval L = Finset.Ioc ⌊L⌋₊ ⌊2L⌋₊`，且 `mem_classicalSieveInterval` 证明在 `L≥0` 时恰好对应实数区间 `L<n≤2L`。原半端点 `L=1/2,n=1` 没有被删除。对目标任意有限 `J⊆(L,2L]`，证明以 `a n := if n∈J then b n else 0` 精确零延拓，同时保持 Fourier 和及系数平方和；没有使用“删去 Fourier 项使平方变小”的错误单调性。

原 H 高度是 `k−1`。`|k−1|≤V` 推出 `k≤V+1`，所以调用 raw H 界的 cutoff 是 `K=V+1`，没有偷换为 `k≤V`。负号 H row 按原定义为零；正号使用同一原 H row。

连续谱使用既有实际身份 `nativeR_eq_geometric`，对 `s*n≠0` 提出同一 `gammaScale (criticalPoint u)`，再用 `critical_prefactor_norm_sq`：

\[
|\mathrm{gammaScale}(1/2+iu)|^2=\cosh(\pi u).
\]

由此 `native_signed_energy_eq_printed` 精确取消 raw 的 `1/cosh(πu)`，得到原 `printedR` 平方能量；随后只扩大积分区间 `[-V,V]⊆[-(V+1),V+1]`。整个 packet 先提出公共 Gamma 因子，符号及相位没有逐项另换。

`original_cut_energy_decomposition` 直接分解原 `regularMeasure`，三项系数分别为 M 的原权重、H 的 `1/(2π)`、连续谱的 `1/π`。因此合并预算恰为

\[
c_\mu=1+\frac1{2\pi}+\frac1\pi.
\]

没有把 trace multiplier 的归一化另混入平方能量预算。

## 4. 可测性及有限能量确实导出 `MemLp`

`Part3ActualContinuousCoefficientMeasurable.lean` 复用历史原系数的有限 channel/dilation 连续性证明路线，逐层使用既有 `reciprocalL_differentiableAt`、Gamma 倒数可微性、有限 divisor/channel 求和及 `kernel_det_ne_zero`。最终以非零 Gamma prefactor 将 `nativeR` 连续性转成同一个 `printedR` 的可测性。零频另按原定义处理；没有额外引入可测性假设、大筛假设或新谱族。

主应用在可数 M/H 行及该实际连续行上证明 packet `A` 可测。先由三项非负 `ENNReal` 能量得到有限的平方 `lintegral`，再使用 `eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top` 导出 `MemLp A 2`。最后才通过非负积分转换及 `ENNReal.toReal_mono` 得到原实积分界。没有从可能被总化为零的实积分直接反推可积性。

## 5. 标量损失和统一常数

被主定理直接消费的 private `s05_original_scalar_budget` 证明：在 `δ≥0,z≥1,V≥1,L≥1/2` 及非负 `C,c_mu,B` 下，

\[
c_\mu C\bigl((V+1)^2+L^{1+\delta}/z\bigr)B
\le (zLV)^\delta(V^2+L/z)
       \bigl(4\,2^\delta c_\mu\max(C,1)B\bigr).
\]

关键是 `(V+1)²≤4V²`、`L≤zLV` 及 `1≤2zLV`；最后一条支付 `L` 允许取 `1/2` 时的损失。因此最终

\[
DN=DM=D_\delta=4\,2^\delta
\left(1+\frac1{2\pi}+\frac1\pi\right)\max(C,1)
\]

在所有目标 level、packet 和 cutoff 之前固定。消费者保留原 `δ = min (1/4) (((σ/280)/8)/(44*(κ+120)))`，由原假设证明其正性，没有改变原指数预算。

## 6. 完整消费者 header 差异及实际消费

与父 accepted `RegularPacketApplicationCheck.lean` 逐项比较，实质差异严格为：

1. 增加新应用 import，并更新 private 检查定理名及说明。
2. 旧任意 `DN,DM` 改为 `CSieve`，随后定义上节统一 `DN=DM`。
3. 旧 applied `_hSieve` 替换为三项 `_hRawMaass/_hRawHolomorphic/_hRawContinuous`。
4. 在原 `δ` 正性证明后，调用 `regularSieve_of_classical_components` 生成与旧 `_hSieve` 精确同型的 `hSieve`。

其余原始算术参数和假设、M/E 类型及 typeclass、`t/RM/lambda/RE`、canonical H 标签及 row、H 的原基与系数假设、`hTest`、`hMaassPacket`、`hGap`、异常谱 packet/fixed/average 假设、原 `hTraceEq` 均保留；输出仍为 `RestrictedMediumTarget F`。从原 `regularPacket_of_maass` 的 `obtain` 开始，后续文本未改。

派生 `hSieve` 在完整消费者中有三处真实用途：

- 传入 `sourceTrace_of_classical_bounds`，与仍显式的 `hTraceEq` 一起供应原 trace 字段。
- 直接填入原 `ClassicalInputs.regularSieve`。
- 将其局部 `MemLp` 部分传给既有 regular packet 应用。

最后仍调用原 `f041RestrictedMedium_of_classical_spectral_inputs`。没有更改原八字段结构，没有更换实际 row，没有新增一个不通向原消费者的包装结论。

此前复核指出未被消费的 private `classicalSieveInterval_pos`；最终源码已删除。其余新增 private 辅助分别由区间零延拓、Gamma 转换、原测度分解、标量预算或可测性链实际调用。本判断是源码引用及数学依赖检查，不替代 kernel 证明值闭包检查。

## 7. 本次可记账的变化与保持开放的输入

| 项目 | 本次结论 |
| --- | --- |
| 原 applied `regularSieve` 直接假设 | 已由三项原 raw 谱能量输入在同一对象上派生，并进入完整原消费者。 |
| `printedR` 可测性及原 cutoff 的 `MemLp` | 在该应用中实际证明并消费，没有作为新假设加入。 |
| Drappeau/Pascadi 三项 raw 大筛本体 | 仍显式外部输入；本次没有证明其本体。 |
| 实际 M/E 基础及原 raw 输入对它们的实例化 | 仍开放；没有断言实际族存在或原外部输入已在该族实例化。 |
| 原 `hTraceEq`、其余 classical/算术前提 | 原样保留。 |
| F041、F043、`hUpper`、S1 根闭合 | 本报告均不声称新增闭合。 |
| 证明范围 | 限于原 S05 必要应用、实际连续行可测性及原消费者连接；没有扩展外部谱理论或另堆对角引理。 |

父任务告知：上述 measurability 模块 strict 编译 `proof4` PASS，主应用模块 strict 编译 `proof7` PASS。本次直接计算的两个源码 SHA-256 与父任务给出的 PASS 对应值一致。**这些编译结果是父任务提供的证据；本复核没有独立运行编译，亦未声称 kernel 验收或私有完整消费者已经通过额外验收。**

