# 原 S03 连续 packet：独立数学与范围核对

日期：2026-12-08。

活动范围：主线 B、S1 `b = 3/4`，原 F041 共用解析路径中 S03
`regularPacket` 的连续分量。此次核对未扩大到 Maass、全纯、异常谱输入或
完整 F041/F043/S1 的闭合。

**核对结论：已读候选没有发现实质数学或范围问题。此结论不是最终形式化验收。**

本次独立核对对象为：

- `ContinuousPointwiseCandidate.lean`
- `RegularPacketAssemblyCandidate.lean`
- `ContinuousPacketApplicationCheck.lean`

另以原 `P3BM001ActualMediumClassicalSpectralReturn.lean` 的 `ClassicalInputs`、
`dephase`、`signedRow`、`regularHeight`，以及原
`P3BM001ActualSquareE2W4DrappeauSignedTrace.lean` 的 `regularMeasure`、
`row`、`embedCusp` 作为合同核对基准。原结构及原 F041 消费者类型没有修改。

## 1. 实际证明的连续分量

固定正层级 `N`、符号 `s = 1 ∨ s = -1`、正整数 `A`，满足
`A.Coprime N`。令 `J : Finset ℕ` 任意，`b : ℕ → ℂ` 任意，且

```text
∀ n ∈ J, 0 < n ∧ n.Coprime A.
```

对每个原 cusp 参数 `c : Parameters N` 和实高度 `u`，定义

\[
L_A(c,u)=\sum_{n\in J} b_n\,e(-sAn/N)\,
  R^{\mathrm{printed}}_{c,1}(sAn,u),
\qquad
L_1(c,u)=\sum_{n\in J} b_n\,e(-sn/N)\,
  R^{\mathrm{printed}}_{c,1}(sn,u).
\]

`continuous_packet_pointwise` 的目标正是

\[
\sum_{c:\mathrm{Parameters}\,N}|L_A(c,u)|^2
\le d(A)^2\sum_{c:\mathrm{Parameters}\,N}|L_1(c,u)|^2.
\]

这里 `d(A) = A.divisors.card`。结论对每个实高度成立，包括 `u = 0`。
两侧保留同一个任意有限 `J` 和同一个 `b`；没有区间、长度、元素个数或额外
系数范数损失，也没有拆开 `J` 后舍弃内部相消。空 `J` 也包含在量词内。

`cusp_phase_eq_dephase` 直接把原 cusp 相位识别为原消费者的私有

```lean
dephase s A N n = phase (-((s * (A : ℤ) * (n : ℤ) : ℤ) : ℝ) / (N : ℝ))
```

没有引入另一套相位或另一个 observing cusp。

## 2. 去因子、完整 cusp Gram 与归一化

算术模块针对当前物理系数定义证明主角色和非主角色 dilation removal。
原 complementary dilation `e` 满足 `e ∣ N`，所以 `A.Coprime N` 自动供应
`A.Coprime e`。配合 `A.Coprime n`，整除 gate 满足

\[
e\mid An\iff e\mid n,
\qquad An/e=A(n/e).
\]

不可整除分支保留为零。非主角色的乘子是当前
`amplitude χ (A : ℤ) (criticalPoint u)`，没有额外置于该乘子外的 `χ(A)`。
固定负号的共同因子是 `star (χ (-1))`。证明没有除以角色值、Gamma、L 函数
或 Bessel 值。

在固定 character channel 中，dilation 展开系数与 `A,n` 无关；同一特征乘子
可以从完整有限系数和提出。主角色和非主角色均有统一界 `‖λχ(A,u)‖ ≤ d(A)`。
随后使用完整的有限 Fourier/Gram 变换：native 侧是全部
`Parameters N` 的和，character 侧是全部 `CharacterSlots N` 的和，精确权分别为
`1/(4π)` 与 `1/(4π φ(band))`。

**这是完整 cusp 和的比较，不是逐 cusp 比较。** 一般不能从此推出每个单独
cusp 的去因子不等式，候选没有作这种推断。后续积分也先汇总所有 cusp，才
使用这一整体不等式。

原归一化等式为

\[
R^{\mathrm{native}}_{c,1}(m,u)
 =\gamma(u)R^{\mathrm{printed}}_{c,1}(m,u),
\qquad |\gamma(u)|^2=\cosh(\pi u)>0.
\]

`nativeR_eq_geometric` 所需的非零频率由 `s = ±1`、`A > 0`、`n > 0`
直接供应。`γ(u)` 对全部 cusp、频率和 `A` 相同，因此整个有限和及其平方范数
都有同一个共同因子。候选通过 `critical_prefactor_norm_sq` 的严格正值在两侧
消去该因子；没有留下额外的 `cosh` 权。

## 3. 原测度、截断及可积性

原测度的字面分解是

\[
\mu_{\mathrm{reg}}=\mu_{\mathrm{Maass}}+\mu_{\mathrm{hol}}+
  \sum_{c:\mathrm{Parameters}\,N}
    (\operatorname{embedCusp}_c)_*(du/\pi).
\]

两种离散权分别是 `1/cosh(π t)` 和 `1/(2π)`。
新增的 `regularDiscreteMeasure` 只是这两个原有离散和的定义性组合。
连续部分仍是原 `du/π`，没有换成另一种归一化测度。

原截断仍为

```lean
spectralCut (regularHeight t k) V
```

在连续嵌入上，`regularHeight` 是实高度 `u`，故这一截断恰为 `|u| ≤ V`。
它不依赖 cusp 参数，允许在完整 cusp 和上一起施加同一个 indicator。
`continuous_sum_integral` 使用原 `embedCusp` 的可测嵌入、原有限 cusp 和及
原 pushforward 测度完成换序；`regularPacket_integral_combine` 随后相加离散
和连续两项，没有假定各个 cusp 分量分别满足不等式。

可积性仅使用原 `regularSieve` 的 `MemLp` 子句。对于非零整数频率 `m`，
选择单点支持 `{|m|}` 和

\[
L=|m|-\tfrac12\ge\tfrac12,
\qquad |m|\in(L,2L].
\]

于是原 S05 子句提供该实际单频率行的 `MemLp 2`；再由有限和及常数乘法闭包
得到任意 packet 的 `MemLp 2`，进而得到平方范数可积性。此过程只用于保证
积分有意义，没有使用单点谱筛数值界来估计整体 packet，因此不产生
`J.card` 或区间尺度损失。没有增加独立可积性假设，也没有通过 trace 收敛
反向取得此处的可积性。

## 4. 统一常数严格先于所有数据

`regularPacket_of_discrete` 使用既有 `divisor_pow_subpower`，以固定正指数
`7/32` 选出一个常数 `D > 0`，使所有正整数 `A` 满足

\[
d(A)^2\le D A^{7/32}.
\]

再定义非负实常数

\[
C=\max(C_R,D).
\]

**`D` 和 `C` 均在所有谱族 `M,H`、层级 `z`、谱参数函数 `t,k`、系数行
`RM,RH`、`A,J,b,V` 之前选定。** 它们不依赖 cusp、频率、谱高度或具体有限
packet。候选没有在每个 `z` 下另选一个常数。

原 `δ ≥ 0` 与 `z,A ≥ 1` 给 `(zA)^δ ≥ 1`，因此

\[
d(A)^2\le C(zA)^\delta A^{7/32}.
\]

离散输入的损失也由 `C_R ≤ C` 单调放大到同一个表达式。该做法使用连续分量
本身较强的 `d(A)^2` 界，没有占用额外的 `δ` 裕量。

在验收候选中，仅统一常数 `CR` 放大为 `CRFull = C`。
`Creg, CE, CA, CJ, DN, DM` 保持原值；原 `J₀`、`δ`、所有参数条件及指数
同样保持。

## 5. 原消费者与尚未闭合的输入

预期的实际消费链为

```text
当前主角色/非主角色 dilation removal 与 multiplier bound
→ 当前 channel removal
→ 完整 cusp Gram
→ continuous_packet_pointwise
→ regularPacket_of_discrete
→ 原 ClassicalInputs.regularPacket
→ f041RestrictedMedium_of_classical_spectral_inputs
```

`regularPacket_of_discrete` 的公开陈述没有连续 packet 假设。
其私有组装引理中的 `hContinuous` 在公开证明中由实际 `printedR` 的
`continuous_packet_pointwise` 消去。

`ContinuousPacketApplicationCheck.lean` 也没有预先假设完整 `ClassicalInputs`
值，而是以原结构实际组装该值。其 `trace` 字段调用先前的
`sourceTrace_of_classical_bounds`，从原 test、regularSieve 和逐分量迹等式取得
原收敛合同；其 `regularPacket` 字段消费本次连续分量及原离散剩余条件。

验收候选仍显式保留以下输入，不能将它们写成已由本轮证明：

- 原 test bound：`hTest`。
- 原 regular spectral sieve：`hSieve`。
- 原 S03 的 Maass＋全纯离散 packet 部分：`hDiscretePacket`。
- 原异常谱间隙：`hGap`。
- 原异常 packet、固定层谱筛与平均谱筛：`hExceptionalPacket`、
  `hExceptionalFixed`、`hExceptionalAverage`。
- 原逐分量带符号迹等式：`hTraceEq`。
- 原算术 admissibility、参数范围及 `UniformAuxiliarySW` 等原 F041 前提。

`hDiscretePacket` 是原 S03 尚未证明的离散部分，不是本次新取得的外部定理。
本轮没有增加另一个连续谱假设来代替待证连续项，也没有重证注册外部定理的
完整本体。Maass、全纯、完整 `ClassicalInputs`、完整 F041、F043、hUpper 和
S1 均不得因本次候选核对被标记为无条件闭合。

## 6. 本次核对时的验证边界

根代理已报告：

- 算术模块通过严格编译（probe4）。
- Gram 模块通过严格编译。

**截至本独立核对，合并后的生产模块及原 F041 application check 的完整验证
仍待完成；原消费者的类型、实际值接入和最终依赖验收不能仅凭候选源码声称
已经通过。** 根代理将另行补入实际验证结果。本文件不替代严格编译记录、
kernel 检查、依赖闭包审计或最终源码身份绑定，也不授予最终接受状态。

独立核对者没有编辑上述三个被审文件，没有运行远端命令或编译器。

## 7. 非阻塞文案意见

ApplicationCheck 注释中的 “precisely its original constants” 可能被误解为
全部数值常数原封不动。实际只将统一 `CR` 放大为 `CRFull`，其余原常数保持；
正式文案应明确这一点。该问题不影响上述候选的数学含义。

## 8. 根复核补记：最终代码与实际消费者已验收

上述第 6 节记录独立读核时的历史状态；其待验收项已由以下实际记录补齐。
三个生产模块及私有原 F041 应用全部严格编译通过，flags 为
`-DElab.async=false -DwarningAsError=true`；四个准确目标的独立
`leanchecker` 均返回 0。

原 F041 私有应用的传递 type/value 闭包覆盖 91,221 个声明：type 引用
16,485，value 引用 90,396，project 声明 4,236 / 模块 364；未解析引用
0。公理仅 `propext`、`Classical.choice`、`Quot.sound`。
`ROOT_CONSUMPTION.json` 给出 18 条实际 value 路径与 14 个直接根记录。
所有新关键供应者、原正交性、原 divisor subpower、前轮 trace 收敛和
原 F041 根均被实际消费。

文案意见已处理：应用注释明确只把 packet 常数统一放大为 CRFull。
第 5 节所列剩余原输入及完整 F041/F043/hUpper/S1 的开放状态保持。
实际对象归档与 fresh-directory 恢复记录另行保存在本增量包及验收目录，
不以本段文字替代对象/哈希核验。
