# F041 原 trace 与 gap 两字段的源层应用审计

日期：2026-12-08（Asia/Shanghai）。
工作基线：UyNewNas/goldbach-formalization，
分支 `codex/line-b-m001-actual-s1-20261201`，
commit `78cdc21a59a8031f75dbb7b0cad8668d9934ec8a`。

范围：S1 \(b=3/4\)，原 F041/F043 共享解析链中的
B-EXT-S01 `ClassicalInputs.trace` 与 B-EXT-S02 `ClassicalInputs.gap`。
结论层级：**SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED**。
正式 `application_status` 仍为 **OPEN_OR_PARTIAL**。

## 1. 真实消费者、复用决定和来源

唯一原合同是
`ImbalancedChen.Part3.M001.F041Drappeau20261203.ClassicalInputs`，
文件 [P3BM001ActualMediumClassicalSpectralReturn.lean](../../ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean)，
blob `3176576378d6e4c145794a96984889b78229c589`。
八个 proof fields、七个常数和全部类型保持不变。

- `trace` 先由同命名空间的 `termwise_trace` 转成原直和测度，
  再由 `actual_packet_trace` 进入原 signed packet；
  `f041RestrictedMedium_of_classical_spectral_inputs` 直接消费该输入。
- `gap` 在同一消费者的
  `VE := ExceptionalOn E levels` 上以
  `fun v => hClassical.gap (lev v) v.2` 使用。
  原 `tau_le_seven_thirtyseconds` 只转换已供给的下界，不能供给下界本身。
- 该必要祖先的下游仍是原 Medium、同实际 tagged smooth 分布和 hUpper 路径。
  本轮没有替代实际 `hAbove`，没有把原稿内估计登记成稿外假设。

复用/成本决定：

| 选择 | 当前证据与决定 |
|---|---|
| 直接使用原外部陈述 | 核对其到上述原字段的实际应用；本轮选择。 |
| 复用已有 Lean 适配 | 原 cusp matrix dictionary、中心延拓、连续归一化、termwise/packet 转换、tau 转换均有现成源码与历史记录；本轮不重写、不重复验收。 |
| 把 B15 opposite 聚合式当通用 trace | 拒绝：它只处理原 block，并仍接收实际 HilbertBasis/Fourier 身份，不能直接消除任意单项 sourceTrace。 |
| 新建较弱 S1 合同或 wrapper | 无实际类型差异需要解决；不创建。 |
| 从头形式化经典谱理论/稿外证明 | 不在已授权证明范围内。 |
| 编译/缓存操作 | 没有新的必要 Lean 目标；本轮未调度。未来实际绑定的成本未知。 |

原稿锁：

- [2026-11-06 analytic-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，
  blob `7cf3bbb16cd8924565eb439e474e0674f04631da`，
  `app:classical`、`ana:regular-norm`、`ana:spectral-polynomial`。
- [Drappeau, arXiv:1504.05549v4](https://arxiv.org/pdf/1504.05549)，
  11 Dec 2016、44 页版本；Lemma 4.3，§4.1.2，
  (4.8)–(4.11)，Lemma 4.5 (4.13)–(4.19)。
  本轮精确 trace 常数以该原文和当前 native Whittaker 约定为准。
- [Pascadi, arXiv:2404.04239v3](https://arxiv.org/html/2404.04239v3)，
  §3.3、Proposition E、Theorem C，作为已登记同一原输入的交叉定位。
  其 DI 特殊函数规范不能不经换算地替换 Drappeau 的数值常数。
- [Kim–Sarnak, Appendix 2, Proposition 2 及紧随几何推论](https://doi.org/10.1090/S0894-0347-02-00410-1)，
  原 JAMS 印刷页 176。
  已读取[原论文完整文字镜像](https://www.academia.edu/51759847/Functoriality_for_the_exterior_square_of_operatorname_GL_4_and_the_symmetric_fourth_of_operatorname_GL_2_)的该处；
  AMS 官方 PDF 此次未能读取，未声称取得官方 PDF 字节或镜像文件散列。

这里只应用已登记外部定理，不重复其证明本体。
S03/S04 的 [packet 审计](../f041_packet_application_20261208/README.md)、
S05–S07 的 [sieve 审计](../f041_sieve_applications_20261208/README.md) 和
S08 的 [test 审计](../f043_above_direction_audit_20261207/ORDINARY_TEST_REUSE_AUDIT.md)
保持原样，以下只调用其已完成源层推导。

## 2. 同一实际谱数据与原测试

每个正整数 level \(z\) 固定原平凡特征的 Maass cusp 正交归一特征基，
并用同一组特征函数在原两个 cusp 的 Fourier 行：

\[
 \sigma_\infty=I,\qquad
 \sigma_1=\begin{pmatrix}\sqrt z&0\\\sqrt z&1/\sqrt z\end{pmatrix}.
\]

原非负 Laplacian 的特征值记为 \(\lambda\)。
Drappeau 写 \((\Delta+s(1-s))u=0\)，与这里
\(\lambda=s(1-s)=1/4+t^2\) 的非负特征值约定一致，
不能把算子符号换成负的 \(\lambda\)。

- \(M_z\) 是这同一基中 \(\lambda\ge1/4\) 的限制，
  \(t=\sqrt{\lambda-1/4}\ge0\)，包括 \(\lambda=1/4\) 的中心点。
- \(E_z\) 是这同一 cusp 基中 \(\lambda<1/4\) 的限制。
  常数模态不属于 cusp 基；S02 给出其正下界。
  原离散谱无有限聚点，所以每个 \(E_z\) 有限。
- \(H_z\) 按偶数 \(k\ge2\) 和相应 Petersson 正交归一基索引。
- 连续谱使用原有限 cusp 参数集 `Parameters z` 和既有
  `nativeR`/`printedR`。不把 Eisenstein 级数当成单个 L² 向量。
- 上述选择先于模式、测试尺度和算术频率。
  可以固定此前 packet 审计所用的原 oldform packet 基；
  trace 与 sieve 并不要求改选另一组谱族。

这些是对实际源对象的指定，不是已经向任意 Lean 参数
`M/H/E/t/k/RM/RH/lambda/RE` 赋予实际身份的证明。

令 \(\Phi(q)=\mathrm{spectralTest}(l,Y_0)(q)\)，\(Y_0>0\)。
原 `spectralTest_contDiff`、`spectralTest_tsupport_strict` 和
`spectralTest_all_endpoint_jets` 给出光滑性及

\[
 \operatorname{tsupport}\Phi\subset(Y_0/16,16Y_0).
\]

因此 \(\Phi\) 具有紧支撑，在零附近及支撑端点外所有 jets 为零，
满足 Drappeau (4.8)。任意给定 \(l,Y_0\) 的导数常数有限；
S01 的等式/可积性不要求给这些局部常数另加算术一致性。
后续 S08 使用的统一模式权仍是原 \(J_0=4\)，不改变其常数次序。

## 3. S01 几何端、正负频率和相位

在 Lemma 4.3 取 \(q=r=z,\ s=1,\ q_0=1\)，原 cusp 对为
\((\infty,1)\)。正模数精确为 \(c\sqrt z\)，其中 \(c\ge1\)、\((c,z)=1\)。

对当前 \(m\ne0,\ n>0\)，Lemma 4.5 的两个正频率取 \(n,|m|\)，
符号取 \(\operatorname{sgn}(m)\)。现有矩阵算术给出

\[
 \mathrm{cuspOneMatrixSum}(z,c;n,m)
 =e(m/z)\,S(n\overline z,m;c),
\]
\[
 q_c=\frac{4\pi\sqrt{n|m|}}{c\sqrt z}.
\]

这正是 `geometry`/`modulusTerm` 和 `actual_packet_trace` 的几何项。
\(\overline z\) 在这里是模 \(c\) 的逆元；原 \((c,z)=1\) gate 保留。
原 packet 系数中的 \(e(-m/z)\) 以后才支付。
不能在 termwise geometry 内提前再去相位一次。

由于 \(\Phi(q_c)\ne0\) 蕴含

\[
 c<\frac{64\pi\sqrt{n|m|}}{Y_0\sqrt z},
\]

固定 \(z,l,Y_0,m,n\) 的几何和实际只含有限多个非零模数项。
没有把离散 \(c\) 和改成积分，没有新增 Jacobian。

谱行次序是
\(R_1(m)\overline{R_\infty(n)}\)，与当前
`regularAtom` 和 `exceptionalSum` 一致。
不交换 cusp，不共轭整个测试，不假定 cusp 1 上逐形式的奇偶身份。

**等指标项：**原 (4.13) 已经是变换后的
\(\mathcal H+\mathcal E+\mathcal M\) 公式，没有额外独立对角项；
(4.14) 则只有 \(\mathcal E'+\mathcal M'\)。
因此这里不再添加或减去一个 \(\delta\) 项。
这也覆盖 \(z=1\)、同号 \(m=n\)；无需用“两个 cusp 不等价”排除它。
此前 Poincaré 推导中的对角处理不能在已变换公式上再支付一次。

## 4. S01 三个正规分量及异常分量

以下 \(J_\nu,K_\nu\) 按当前 native/Drappeau 约定，
\(I_k(\Phi)=\int_0^\infty J_{k-1}(q)\Phi(q)\,dq/q\)。

### 4.1 Maass 与中心点

原 Whittaker 行使用
\(W_{0,it}(4\pi|n|y)=2\sqrt{|n|y}\,K_{it}(2\pi|n|y)\)。
吸收 \(\sqrt{|n|}\) 后，当前物理径向项为
\(2\sqrt y\,K_{it}(2\pi|n|y)\)，所以
当前 \(R^M=\sqrt{|n|}\rho^{D}\) 正好吸收原式的
\(\sqrt{|mn|}\)。两符号 multiplier 分别为

\[
 T^+(t)=\frac{2\pi i}{\sinh(\pi t)}
       \int_0^\infty(J_{2it}(q)-J_{-2it}(q))\Phi(q)\frac{dq}{q},
\]
\[
 T^-(t)=8\cosh(\pi t)
       \int_0^\infty K_{2it}(q)\Phi(q)\frac{dq}{q}.
\]

它们就是现有 `signedRegularTransform`。
Maass 测度保持 \(1/\cosh(\pi t)\)，不重复吸入行或 multiplier。

在 \(t=0\)，同号使用已有真正的可去延拓
\[
 T^+(0)=-8\int_0^\infty
           \left.\partial_\nu J_\nu(q)\right|_{\nu=0}\Phi(q)\frac{dq}{q}.
\]
`plusTransform_eq_printed`、`printedPlus_tendsto_zero`、
`plusTransform_zero` 已给出原表达及中心值。
不能把 Lean 的零分母总化值当成该中心值。
负号在 \(t=0\) 直接为 \(8\int K_0\Phi\,dq/q\)。

### 4.2 全纯常数

由原 Fourier 约定
\(\rho^D_{\mathfrak c}(n)=\psi_{\mathfrak c}(n)/(4\pi n)^{k/2}\)，
与冻结稿
\[
 R^H_{\mathfrak c}(n)
 =\sqrt{\frac{(k-1)!}{(4\pi)^{k-1}}}
       n^{-(k-1)/2}\psi_{\mathfrak c}(n),
\]
直接得到
\[
 \Gamma(k)\sqrt{mn}\,
 \overline{\rho^D_\infty(n)}\rho^D_1(m)
 =\frac1{4\pi}R^H_1(m)\overline{R^H_\infty(n)}
 \quad(m>0).
\]

乘 Drappeau 的 \(4i^k I_k(\Phi)\) 后，恰好等于
当前测度 \(1/(2\pi)\) 乘当前 multiplier \(2i^k I_k(\Phi)\)。
阶乘或 \(2\) 不能再重复支付。\(k=2\) 也在范围内。
负号时原式没有全纯项，当前 hol multiplier 与负频率行的零延拓一致。

### 4.3 连续归一化

现有身份对两条非零频率都成立：
\[
 R^{\mathrm{native}}_{b,\mathfrak c}(n,t)
 =\gamma(t)R^{\mathrm{printed}}_{b,\mathfrak c}(n,t),
 \qquad |\gamma(t)|^2=\cosh(\pi t).
\]
所以
\[
 \frac{T^\pm(t)}{\cosh(\pi t)}
  R^{\mathrm{native}}_{b,1}(m,t)
  \overline{R^{\mathrm{native}}_{b,\infty}(n,t)}
 =
 T^\pm(t)R^{\mathrm{printed}}_{b,1}(m,t)
  \overline{R^{\mathrm{printed}}_{b,\infty}(n,t)}.
\]

左侧按定义是 `nativeContinuous`，右侧由
`normalized_continuous` 与它相等。
当前连续原子另有 \(1/4\)，测度为 \(dt/\pi\)，
合起来仍是原 \(dt/(4\pi)\) 的 native 积分。
已有 `normalized_continuous` 和 `termwise_trace` 明确保留了这个因子。
不额外加入 \(\cosh\)，也不把连续测度改成另一规范。

### 4.4 异常标量及有限 level

对原异常标签令
\(\theta=\sqrt{1/4-\lambda}=\tau(\lambda)/2\)。
S02 给出 \(0<\theta\le7/64<1/2\)，从而
\(\cos(\pi\theta)>0\)；相关正号分母也没有零点。

同号的原 Maass 标量在 \(t=i\theta\) 上成为
\[
 \frac{\mathrm{exceptionalWeight}(\Phi,\theta)}{\cos(\pi\theta)}.
\]
已有 `complementaryKernel` 的定义正是该 J 分子的延拓。
负号则由 \(K_{-2\theta}=K_{2\theta}\) 得到
\[
 \frac{T^-(i\theta)}{\cos(\pi\theta)}
 =8\int_0^\infty K_{2\theta}(q)\Phi(q)\frac{dq}{q}
 =8\,\mathrm{kTransform}(\theta,\Phi).
\]
这正是原 `exceptionalMultiplier`；负号不残留额外 cos 分母。

对 \(\widetilde E=\sum_{z'\in\mathrm{levels}}E_{z'}\)，
已有 \(z\in\mathrm{levels}\) 时，
\[
 v\in E_z\longmapsto ((z,h_z),v)
\]
把 \(E_z\) 与 `level=z` 的过滤项一一对应。
同一特征值、同一两 cusp 行和标量逐项保留。
原 level 异常和没有重复、遗漏或 \(|\mathrm{levels}|\) 损失。
S01 只在 \(z\in\mathrm{levels}\) 下要求该公式，不扩大其量词。

## 5. S01 要求的绝对收敛，不仅是形式等式

`sourceTrace` 的前三项分别是 Maass 的加权范数和可和、
全纯的加权范数和可和，以及每 cusp 的 `nativeContinuous` 可积。
不能只引用公式的右端，忽略这些条件。

复用 S05/S08 已完成的原应用。
实际消费者选取
\[
 \delta=\min\left(\frac14,
  \frac{(\sigma/280)/8}{44(\kappa+120)}\right),
 \qquad \sigma>0,\quad\kappa\ge0,
\]
故 \(0<\delta\le1/4\)。

固定本条 trace 的 \(z,l,Y_0,m,n\)。
单点频率 \(|m|\) 和 \(n\) 分别取
\(L_m=|m|-1/2\)、\(L_n=n-1/2\)、
singleton \(J\) 和系数 \(1\)。
它们都满足 S05 的 \(L\ge1/2\) 及 \((L,2L]\) 支持。
因此原两行在 \(|h|\le T\)、\(T\ge1\) 上的平方能量均为
\(O_{z,m,n,\delta}(T^{2+\delta})\)，且局部属于 L²。

令
\[
 F(v)=\mathrm{multiplier}(v)\,
       R_1(v,m)\overline{R_\infty(v,n)}
\]
并取固定 \(T_*\ge1\) 且 \(T_*\ge\mathrm{regularBase}(Y_0)\)。

可测性分别来自：离散可数标签；原连续行的可测代表；
原 J/K 测试积分在实高度上的连续性（同号在零点用既有延拓）。
在固定紧高度区间，multiplier 有界；
局部 L² 的两行由 Cauchy–Schwarz 给出 \(F\) 的 L¹ 性。

在 \(T_j<|h|\le2T_j\)、\(T_j=2^jT_*\) 上，
S08 与 Cauchy–Schwarz 给出
\[
 \int_{\text{shell }j}|F|\,d\mu_z
 \ll_{z,l,Y_0,m,n,\delta}
 T_j^{-1/2+\delta}+Y_0T_j^{-1+\delta}.
\]
由于 \(\delta\le1/4\)，两个幂均严格为负，
几何级数可和。得到整个原直和测度上的绝对 L¹。

原测度三个分量均非负，因此其 Maass/hol 分量分别给出
`sourceTrace` 所要求的两项 `Summable`。
每个连续分量是 \((dt/\pi)\) 下的 \(F_b\)，
而 \(\mathrm{nativeContinuous}_b=4F_b\)；
有限 cusp 直和的 L¹ 因而也给出每 cusp 的原 Lebesgue 可积性。

这里的局部收敛常数可以依赖已固定的单项数据；
没有改变七个经典统一常数的选择顺序。
Cauchy–Schwarz 和收敛论证只支付可积性，
**trace 等式本身仍来自已登记的原 Lemma 4.5**。
不是从不等式推导 trace，也没有把总化积分误当成收敛证明。

## 6. S02 在同一实际异常谱上的应用

Kim–Sarnak Appendix 2 Proposition 2 后的原文几何推论
直接对 congruence subgroup 给出
\(\lambda_1(\Gamma)\ge975/4096\)。
应用于 \(\Gamma_0(z)\) 与任一原非零 cusp eigenvector 即得
\[
 \frac{975}{4096}\le\lambda_1(\Gamma_0(z))\le\lambda_z(v).
\]
而 \(v\in E_z\) 的定义给出 \(\lambda_z(v)<1/4\)。
两者合并，正好是原 `gap` 字段。

- 下界来自已登记原结果；严格上界来自异常标签。
- 几何推论覆盖整个 level-\(z\) cusp 空间，包括 oldforms。
  不把索引缩成 newforms，不要求 packet 的有限素数 Hecke 因子相等。
- 所有正整数 \(z\) 都在范围内，包括 \(z=1\)；
  未使用或声称 \(E_1\) 为空。
- Fourier 缩放和 cusp scaling 不改变该非负 Laplace eigenvalue。
  仍须是同一 eigenfunction 的实际行。
- 本字段使用 archimedean/Laplace 谱隙；
  S03/S04 的 coprime Hecke 成本来自原 Proposition 2 的有限素数部分，
  两种应用不能互相替代。
- 不新增 \(\delta\)、模数或系数支持条件，也没有 level 依赖常数。

\[
 \frac14-\left(\frac7{64}\right)^2=\frac{975}{4096},
 \qquad 2\cdot\frac7{64}=\frac7{32}.
\]
原 `ExceptionalWeightExtension.tau_nonneg` 与
`tau_le_seven_thirtyseconds` 已经完成这个下游转换。
本轮不重建转换引理，不将该条件引理说成谱隙供应者。

## 7. 复用的精确源码与已存接口边界

以下文件均在当前基线读取；本轮没有 fresh Lean/kernel 验收。
除特别注明外，路径位于本目录上两级的 `ImbalancedChen/`。

| 声明/作用 | 文件 | Git blob |
|---|---|---|
| 原八字段、实际 F041 consumer | P3BM001ActualMediumClassicalSpectralReturn.lean | `3176576378d6e4c145794a96984889b78229c589` |
| sourceTrace、normalized_continuous、termwise_trace、actual_packet_trace | P3BM001ActualSquareE2W4DrappeauSignedTrace.lean | `fcd1b015e6ca2bfed6361dead6adca27e8a36ced` |
| cuspOneMatrixSum_eq_phase_mul_kloosterman | Part3OriginalNonzeroCuspOneSource.lean | `84c54052412a8b1980203929c96a4acfd5776787` |
| spectralArgument、spectralScale | Part3ActualPoissonNormalizedFScalar.lean | `4fde3f50d4401a6fddc5ada8208889ac3a1d10d8` |
| spectralTest_tsupport_strict、spectralTest_all_endpoint_jets | Part3OriginalFullModulusTestJets.lean | `ae2ca6dea93aef5ff94d51ce26152c42b3813c84` |
| signedRegularTransform、plusTransform_zero、printedPlus_tendsto_zero | Part3OriginalPositiveMaassCentralTransform.lean | `c5a6d1b60f3a773649f6c9a5cb23ccb037282172` |
| moment、holWeight | Part3ActualPositiveHolomorphicWeights.lean | `8f588385dfcf48605e660d77fabee15b75eeb614` |
| complementaryKernel | Part3ActualPositiveJRotationPair.lean | `1d8ce438f7b14ce5ae0429015fbe0d522831cb3d` |
| exceptionalWeight、exceptional_transform | Part3ActualPrescribedPositiveJ.lean | `51c1a09d0d9d7ddd4e3e93f901289788edb1da5c` |
| f041B15_opposite_trace_of_maass_basis | P3BM001ActualSquareE2W4B15OppositeMaassTrace.lean | `5d210a81bea07ec0f28ac36a9f19c6f174c563be` |
| f041B15_opposite_continuous_printed_trace | P3BM001ActualSquareE2W4B15OppositeContinuousTrace.lean | `17b319623adc72cef43c7cdeed58900e92d88b39` |
| kTransform（参数 ν 表示阶 2ν） | Part3PrescribedNegativeKExchange.lean | `1a0c50dc75aecd1fe0b1e6b5a31bbaf2e811508e` |
| tau_nonneg、tau_le_seven_thirtyseconds | 仓库根 ImbalancedChen/Part3ExceptionalWeightExtension.lean | `3d187ff52e47eafebe9d74302a01f67948232c5c` |

完整命名空间：

- trace/consumer：`ImbalancedChen.Part3.M001.F041Drappeau20261203`。
- B15 opposite：`ImbalancedChen.Part3.M001`。
- matrix：`ImbalancedChen.Part3.OriginalNonzeroCuspOneSource20261102`。
- scalar：`ImbalancedChen.Part3.ActualPoissonNormalizedFSourceOnly`。
- jets：`ImbalancedChen.Part3.OriginalFullModulusTestJets20261102`。
- central：`ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110`。
- hol：`ImbalancedChen.Part3.ActualPositiveHolomorphicWeights20261112`。
- positive kernels：`ImbalancedChen.Part3.ActualPositiveJRotationPair20261112`。
- positive weights：`ImbalancedChen.Part3.ActualPrescribedPositiveJ20261112`。
- kTransform：`ImbalancedChen.Part3.ActualOppositeBesselTransform20261112`。
- tau：`ImbalancedChen.Part3.ExceptionalWeightExtension`。

B15 已有 opposite Maass 定理仍显式要求实际
`HilbertBasis`、`MemLp U`、`hBasis` 和两 cusp 的 `hFourier`。
它与 continuous 版本输出原 block 的加权聚合式；
不能因为文件已导入，就宣称通用 `sourceTrace` 字段已经构造。

## 8. 终端增量与下一必要动作

S01 的正号/归一化/中心点及绝对收敛经主代理与独立代理复核，
负号/连续因子/异常标量由另一独立代理复核；
S02 原文几何推论、异常标签和旧转换由另一代理复核。
提交前仍须保持源层证明与 Lean 验收层级分开。

| 项目 | 本轮结果 |
|---|---|
| 活动阶段/root | S1 \(b=3/4\)，原 F041/F043 → actual hUpper |
| 解除的源层应用问题 | S01 的两符号、全部归一化、等指标、有限 level、前三项收敛；S02 对同一实际异常谱的精确应用 |
| 本轮 source application review 完成数 | 2 |
| 累计八原字段的 source application review | 8/8；不等于八个 Lean proof terms |
| 正式字段状态 | 八项仍为 OPEN_OR_PARTIAL |
| 新 Lean 声明/编译/kernel 验收 | 0 / 0 / 0 |
| 新数值证书覆盖 | 0 |
| 新冻结 F 闭合/S1 根闭合 | 0 / 0 |
| 合同与旧审计 | 原八字段源码、S03–S08 的既有审计、冻结稿/S2 均不改变 |
| 原 formal 阻塞集之后 | 同一实际谱族及原结构值的 Lean 绑定、实际 hAbove、同 rho 的其余原 hUpper 前提仍 OPEN |
| 下一必要动作 | 只处理现有真实绑定/稿内解析缺口；不重做八项已完成源层应用或稿外谱理论证明 |

共同参数次序也保持可同时满足：实际 \(\sigma,\kappa\) 先确定同一个
\(0<\delta\le1/4\)，取已核对的 \(J_0=4\)，再按各原应用选择七个常数，
最后量化 level、模式、尺度、符号、支持、系数和有限 level 集。
S01/S02 不新增常数选择条件；这里没有另建参数合同。

本轮没有新数学假设、伪造谱族、参数顺序改动或第二套合同。
实际 `hAbove` 的 uniform log-saving 仍未由这些来源应用推出。
本轮没有编译对象或证书可新增归档，因此没有新增 Release。
