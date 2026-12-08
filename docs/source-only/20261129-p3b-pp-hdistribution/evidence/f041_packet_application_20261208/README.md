# 主线 B：原 ABL packet 两字段的应用核对

日期：2026-12-08。活动目标：S1 `b = 3/4`，原 F041/F043 共用解析路径。
核对基线：`4d8ed3ab83b4265a9b546da7635e92cb15f7df93`，
分支 `codex/line-b-m001-actual-s1-20261201`。

**本轮补齐 B-EXT-S03 `regularPacket` 和 B-EXT-S04 `exceptionalPacket`
在原经典谱数据上的源层应用推导。状态为
`SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED`。**
原 `ClassicalInputs` 的八字段、所有实际调用和外部定理本体边界保持不变。
没有构造该结构的 Lean 值，没有新增已验收证明、F 公式或 S1 根闭合。

## 1. 实际缺口与允许的工作

原消费者是
`ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs`。
其合同文件为
[`P3BM001ActualMediumClassicalSpectralReturn.lean`](../../ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean)，
blob `3176576378d6e4c145794a96984889b78229c589`。
它直接调用已有两个 packet 字段，后续的实际参数代入和 `z ≤ 2Z`
规模比较已经写入原证明。本轮不另建接口。

待核对的应用细节是：字段允许任意有限 `J`、原同一系数 `b`，
右侧只有 `(z*A)^δ * A^(7/32)`，没有区间长度损失；异常字段还允许任意
`W ≥ 0`。直接照抄 ABL Lemma 3.2 的一般 dyadic 结论，不能自动支付这些精确条件。
这里沿冻结稿已有的 **单个 coprime packet 范数比较**，在原 ABL Lemma 3.1
及 (3.3) 的范围内完成核对，不重证 ABL、Kim–Sarnak、Young 或谱分解本体。

原始来源：

- [冻结 analytic appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，
  blob `7cf3bbb16cd8924565eb439e474e0674f04631da`，`app:classical`、`ana:regular-norm`。
- [冻结 fixed-d ABL 应用审计](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/proof-library/source/fixed-d-abl-packet-input-audit-20261010.txt)，
  blob `c695385085842bd0d81746a64d2495deb93becc7`，第 3–4 节。
- [Assing–Blomer–Li v1](https://arxiv.org/abs/2005.13915v1)，PDF 第 8–11 页，
  Lemma 3.1、(3.3)、Lemma 3.2 及其全纯/连续分支说明。
  本轮实际打开的 arXiv PDF 标识为 `2005.13915v1`, 28 May 2020。
- Kim–Sarnak 及 Young 是原登记 S02/S04、L02 中已有的外部输入；本轮没有增加外部假设。

## 2. 原字段的参数和精确去相位

用 `ε ∈ {−1,1}` 表示字段中的符号 `s`，与 ABL 的 cusp denominator 区分。
固定 `z ≥ 1`、`A ≥ 1`、`(A,z)=1`、有限 `J ⊂ ℕ`，且
`n ∈ J ⇒ n>0 ∧ (n,A)=1`。令

\[
L_A(v)=\sum_{n\in J}b_n e(-\varepsilon A n/z)R_{v,1}(\varepsilon A n),
\qquad
L_1(v)=\sum_{n\in J}b_n e(-\varepsilon n/z)R_{v,1}(\varepsilon n).
\]

这两个表达式分别就是原字段两边的 `dephase` 与同一 `signedRow`/`RE`。
没有把 `b` 换为另一个系数族，也没有拆开 `J` 后丢失其内部相消。

ABL 的参数代入为 `Q=z, q=1, r=z, s_ABL=1`、平凡特征。
设新形式层级为 `Q_f | z`、oldform dilation 为 `d | z/Q_f`。
Lemma 3.1 的整数为

\[
K=\gcd\!\left(\frac{z}{\gcd(dQ_f,z)},A^\infty\right)=1.
\]

第一项整除 `z`，而 `(A,z)=1`，故最后一步成立。
Lemma 3.1 另外要求的两个频率互素，正是当前已有的 `(A,n)=1`。
在 DI 行归一化 `R(m)=\sqrt{|m|}\rho^{ABL}(m)` 下，原引理给出

\[
R_{f_d,1}(\varepsilon An)
 =\lambda_d(A)e\!\left(\frac{\varepsilon(A-1)n}{z}\right)
 R_{f_d,1}(\varepsilon n).
\]

因此对每个原 dilation，逐项有

\[
e(-\varepsilon An/z)R_{f_d,1}(\varepsilon An)
 =\lambda_d(A)e(-\varepsilon n/z)R_{f_d,1}(\varepsilon n),
\qquad L_A(f_d)=\lambda_d(A)L_1(f_d).
\tag{1}
\]

正负两个符号都用原引理的相应符号分支。全纯行在非正整数处按现有 `row`
定义延为零，所以负号全纯分支两边均为零。此处不增加“所有 dilation
有同一 Hecke 特征值”的前提。

## 3. 原 packet 内的范数比较

在一个固定的新形式 oldspace 中，取原 ABL (3.3) 的正交归一基
`e_g = Σ_{d|g} ξ_g(d) f_d`，每个原 dilation 满足 `‖f_d‖=1`。
记 dilation 个数为 `D`，并记

\[
F^2=\sum_g\sum_{d\mid g}|\xi_g(d)|^2,
\qquad \Lambda_A=\sup_d|\lambda_d(A)|.
\]

对每个 `g` 先做有限 Cauchy–Schwarz，再对 `g` 求和，得到

\[
\sum_g |L_A(e_g)|^2
 \le \Lambda_A^2 F^2\sum_d |L_1(f_d)|^2.
\]

由于 `e_g` 是这个有限维 oldspace 的同一正交归一基，且 `‖f_d‖=1`，
该空间上的原有限 Fourier 泛函满足

\[
|L_1(f_d)|^2\le\sum_g |L_1(e_g)|^2.
\]

合并即得

\[
\sum_g |L_A(e_g)|^2
 \le D F^2\Lambda_A^2\sum_g |L_1(e_g)|^2.
\tag{2}
\]

若所用 Fourier 约定对向量共轭线性，展开中的系数换为 `conj ξ_g(d)`；
同一个平方范数计算不变，不需要改变 `b`。

用 `d(n)` 表示正整数约数个数。ABL (3.3) 允许先固定一个绝对的
`ε_ξ=1/8`，其指数 `7/64−1/2+ε_ξ<0`，所以 `|ξ_g(d)|≤C_ξ`
对层级、新形式、dilation 和谱参数一致成立。于是

\[
D\le d(z),\qquad F^2\le C_\xi^2 d(z)^2,
\qquad D F^2\le C_\xi^2 d(z)^3.
\tag{3}
\]

这是冻结稿 packet 范数论证的一个显式、足够保守的除数界。
Maass（包括异常 Maass）的原 Hecke 界给出
`Λ_A ≤ d(A) A^(7/64)`；全纯及临界线连续分支使用 ABL 原说明中的
`θ=0`，故可用更强的 `Λ_A ≤ d(A)`。三个分支统一放大到

\[
C_\xi^2 d(z)^3d(A)^2 A^{7/32}.
\tag{4}
\]

所有求和都在 **一个已经固定的 A** 上。没有对 `ν` 再做三角不等式，
也没有调用带 `N^ε` 的一般 dyadic reduction；因此 (4) 不依赖 `J`
的长度、位置、元素个数或 `b`。

## 4. 常规谱的原测度与连续项

在每个 Maass oldspace 内，`t`、`1/cosh(πt)` 和条件 `|t|≤V`
都不随 dilation 改变；全纯 oldspace 内的 `k−1`、截断和 `1/(2π)`
也不变。因此可先将 (2) 乘以原非负谱权，再在原谱族上相加。
全纯 `R^H` 的 Petersson/频率归一化正是冻结稿 `ana:regular-norm`
中的定义，适用 ABL Lemma 3.2 所说明的归一化全纯版本。

连续分支使用 **Young 的形式内积及原已登记连续谱规范**。固定实高度后，
先在每个 character oldspace 中进行同一个有限维范数计算，再转回原完整
cusp 和并积分。这里没有将单个 Eisenstein series 当作平方可积 cusp form。
固定高度的基转换几乎处处成立就足够；不额外要求中央退化点也有同一组点态基。

当前实际行的已存在归一化关系为

\[
R^{native}_{\mathfrak d,1}(m,t)=\gamma(t)R^{printed}_{\mathfrak d,1}(m,t),
\qquad |\gamma(t)|^2=\cosh(\pi t).
\]

`γ(t)` 对 cusp、频率和 `A` 都相同。因此，对上面任意同一个有限系数和，

\[
\frac1{4\pi\cosh(\pi t)}\sum_{\mathfrak d}|L^{native}(\mathfrak d,t)|^2
 =\frac14\left(\frac1\pi\sum_{\mathfrak d}|L^{printed}(\mathfrak d,t)|^2\right).
\tag{5}
\]

右边括号中就是当前 `regularMeasure` 的连续能量密度。两侧去因子不等式
同时乘 `4`，损失 (4) 不变；原 `dt/π` 测度未增加 hyperbolic 因子。

归一化直接复用当前
[`P3BM001ActualSquareE2W4DrappeauSignedTrace.lean`](../../ImbalancedChen/P3BM001ActualSquareE2W4DrappeauSignedTrace.lean)
（blob `fcd1b015e6ca2bfed6361dead6adca27e8a36ced`）所消费的
`nativeR_eq_geometric` 和 `critical_prefactor_norm_sq`。
已有 `normalized_continuous` 是乘积迹归一化；本轮不复制该引理。

两个所需当前声明的完整名字及源身份为：

| 声明 | 当前源文件 | blob |
|---|---|---|
| `ImbalancedChen.Part3.GeometricCriticalEisenstein20261123.nativeR_eq_geometric` | `Part3ActualNativeRGeometric.lean` | `b96b77ed3bbacfe74cb28c9e946d933211b25a1b` |
| `ImbalancedChen.Part3.ActualContinuousCriticalPrefactor20261202.critical_prefactor_norm_sq` | `Part3ActualContinuousCriticalPrefactor.lean` | `0dfa3b880d93df93e24f9ae08ecef7224791e080` |

前者要求指数非零；这里的 `n>0,A>0,ε=±1` 正好保证 `εn` 和 `εAn`
非零。后者对每个实 `t` 成立。当前 `Part3ActualContinuousClassFourier.lean`
（blob `6070add15d5627011cf1095f974005e2206b6e48`）中的 `channelR`、
`inverseWeight`、`nativeR` 与历史所用定义文本相同；有限变换系数不依赖 `n,A`，
因此原 Gram 转换可用于同一个任意有限行。

历史 T08 的 `full_continuous_removal`、`original_native_removal` 和
`original_cumulative_removal` 已记录原实际行的连续去因子源证明，损失仅为
`d(A)^2`。它们是对本次归一化和相位的复用核对，不是本轮新证明。
历史 registry 明记 `compiled=false, kernel_verified=false`，且其 terminal
量化历史 `OriginalData/Row`，不具有当前任意 `A,J,b` 字段的直接类型。
不能因此登记成已编译或直接可调用的 `regularPacket` 供应者。

实际复读的历史源身份如下；这是内容绑定，不是当前编译验收：

| 历史源文件 | Git 内容 blob | SHA256 |
|---|---|---|
| `Part3OriginalContinuousClassRemoval.lean` | `0342332defdd62ee71e90d33c06ad3b634536b11` | `9f71e47a951a619efe983dee9f38496ae139d55be4adeb81352f01be91ebe46d` |
| `Part3OriginalContinuousCuspGram.lean` | `f5de45d10eb2cd96eadc16b0c3fbf2c314555209` | `d95d490926bdc12aff7a32bfb9ef0a031a5121e70af0436e49cf083c343ff117` |
| `Part3OriginalCumulativeContinuousRemoval.lean` | `c6d0ad7b853a4f23d045196aabf06ad9728bc698` | `081e4eacb39a280ddf6734713a76032e4d81034812134875775db722503df6ee` |

其中 `OriginalContinuousCuspGram20261110.native_mass_eq` 已量化任意
`S : Finset ℕ`、`w : ℕ → ℂ`、`ind : ℕ → ℤ`；只有 removal 的实际
terminal 使用历史固定行。这一区别使 Gram 变换可以复用，但不能将旧 terminal
直接说成当前整个 `regularPacket`。

任意有限 `J` 的有限高度可积性，可由同一原 `regularSieve` 输入对有限个
dyadic 支撑片的 `MemLp` 结论及有限和得到。这只用于保证积分有意义；
(2) 始终作用于完整 `J` 的泛函，不把分片个数或区间长度引入范数估计。
没有新增第九个经典输入。

综上得到原 `regularPacket` 的两个完整原能量之间的比较。

## 5. 异常权与有限 level 集合

异常 Maass oldspace 的 Laplace 特征值 `λ` 固定，所以
`W^tau(λ)` 是该 packet 上的同一非负实数。对任意 `W≥0`，
直接将 (2) 乘以该数，再对异常 packets 求和即可。

这一步不通过 ABL 印文中只写 `W≥1` 的聚合权结论，也不用对 `W`
做单调放大；因此原字段的 `W=0` 和 `0<W<1` 同样覆盖。
`Real.rpow` 的零底数约定在两边相同，非负性已足够，不做除以 `W` 的操作。

原 `ExceptionalOn E levels` 仅是各 level 的有限 sigma 总族。
若 `z∉levels`，字段的 `level=z` 滤和两边都是零；若 `z∈levels`，
该滤和逐项就是同一 `E z` 的完整求和，没有少掉或重复某个谱标签。
因此可以在相同有限滤和内使用 (2)，保留原 `λ`、`RE` 和权。
不需要为这个已明确的有限重索引另建 wrapper。

## 6. 一致常数及实际消费者

上述界需要的指数条件是 **`δ>0`**。对每个固定正 `δ`，约数界给出

\[
d(z)^3\le C_{\delta,1}z^\delta,
\qquad d(A)^2\le C_{\delta,2}A^\delta.
\]

故存在只依赖 `δ` 和原固定归一化的常数 `C_δ≥0`，使 (4) 不超过

\[
C_\delta(zA)^\delta A^{7/32}.
\tag{6}
\]

可以在所有 `z, ε, V, A, J, b, levels, W` 之前选择
`CR, CE ≥ C_δ`。常数不在固定实际模式、行、截断或谱点之后选择。
这里没有声称任意 `δ≤0` 的同一界，也没有给原结构添加 `δ>0` 字段。

实际 F041 消费者已固定

\[
\delta=\min\left(\frac14,
\frac{(\sigma/280)/8}{44(\kappa+120)}\right)>0
\]

因为其原前提有 `σ>0`、`κ≥0`。所以严格正条件在实际调用中已经满足；
原证明局部只需要使用 `0≤δ`，不影响此处选择统一常数时的严格正性。

实际代入仍为 `A=|a.residue|*ν`、原 composite sign `sgn∈{−1,1}`
及原互素 carrier。异常权为 `W=1+Z/(Y/ν)`。原文件已经直接调用
`hClassical.regularPacket` 和 `hClassical.exceptionalPacket`，并由 `z≤2Z`
支付 `(zA)^δ≤(2ZA)^δ`；本轮不重写这些已存在的调用。

## 7. 验收边界与真实增量

源层应用核对结果：

| 项目 | 本轮结果 |
|---|---|
| S03 原 finite-support、同系数、同去相位、统一常数的适用性 | 源推导完成 |
| S04 同一异常族、非负权全范围及有限 level 滤和的适用性 | 源推导完成 |
| 原正测度、谱归一化、实际 `A`/符号/互素条件 | 保留并核对 |
| 新外部数学输入、新自由假设、新 Lean 接口 | 0 |
| 新 Lean 证明项、编译、独立 kernel 验收、数值覆盖 | 0 |
| 新完整冻结 F 公式、S1 根闭合 | 0 |

本次独立复核覆盖 (1) 的 K/相位、(2) 的有限维范数、(3)–(6) 的常数与权，
并核对历史连续源终端的量词范围和当前测度转换。它不是 Lean kernel 检查。
无新 `.olean` 或昂贵验收产物可归档；本轮不触发编译或缓存重建。

原结构在 Lean 中仍显式接受 `M,H,E,t,k,RM,RH,lambda,RE`；
把它们绑定为同一真实谱族并构造八字段结构值的工作尚未完成。
此处只证明经典外部输入在冻结稿所指定的实际谱数据上满足所需 packet 形式，
不声称对任意传入的函数族都成立。

S01 最近的 B15 入口仍要求 actual Hilbert basis、L² 代表和两 cusp Fourier 行；
S08 的源层测试应用虽已完成，现有调用仍是原 `hClassical.test` 的投影。
不因这两项接口审计另建假谱族、假设或重复 helper。
两个 packet 字段的正式 `application_status` 保持 `OPEN_OR_PARTIAL`；
源层完成单独登记。F041/F043、实际 `hAbove`、A/B 完整应用和 `hUpper`
均未因本轮源推导关闭。1106 冻结原式及 S2 不变。
