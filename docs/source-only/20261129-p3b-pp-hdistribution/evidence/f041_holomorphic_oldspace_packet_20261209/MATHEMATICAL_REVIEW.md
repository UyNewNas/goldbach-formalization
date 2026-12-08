# 原 S03 全纯 oldspace 有限范数祖先：数学与范围复核

## 结论与计数

**数学审查 PASS。** 当前生产声明在原实际全纯 Forms 空间上证明有限 oldspace 的相对 packet 范数比较，私有应用证明同一固定 oldspace 的原正号全纯贡献。它实现准入指定的原稿式 (2) 的一个必要有限祖先。

本轮计数：**必要 finite ancestor +1；完整 F 公式 +0；S1 完整闭合 +0；coverage +0。** 未据此关闭完整 S03、`hDiscretePacket` 或 F041 根。原八字段 `ClassicalInputs` 合同保持原样。

本复核只读取当前下列三份文件，未启动编译、未修改证明、未增加源码搜索：

- `/workspace/scratch/acc6aae0afc9/b-oldspace/Part3ActualHolomorphicOldspacePacket.lean`
- `/workspace/scratch/acc6aae0afc9/b-oldspace/HolomorphicOldspaceApplicationCheck.lean`
- `/workspace/scratch/acc6aae0afc9/b-oldspace/ADMISSION.md`

准入基线为 `c79d26d39a0b73715012d394761365549ebc8a7f`。原实际源码关系沿用本轮已核对的引用；源字节、对象及机器回执的最终绑定由根节点归档，本说明不代替这些记录。

## 1. 实际对象与规范化绑定

生产命名空间为 `ImbalancedChen.Part3.ActualHolomorphicPacket20261209`。实例不是任意替代谱族；其环境和泛函逐项固定如下。

| 对象 | 当前实际绑定 | 数学作用 |
| --- | --- | --- |
| 环境空间 | `OriginalHolomorphicPeterssonSpace20261112.Forms N (j + 1)` | 原 level `N`、权 `2 * (j + 1)` 的实际 cusp forms。 |
| 内积和范数 | 原 `OriginalHolomorphicPeterssonSpace20261112` scoped 实例 | 原未缩放 Petersson 内积；`S : Submodule ℂ (Forms N (j + 1))` 继承该范数。 |
| Fourier 泛函 | `OriginalPeterssonPretrace20261112.raw` | 原实际 cusp frame 的 q-expansion 系数，已有复线性映射。 |
| cusp | `Gamma0ActualCuspsSourceOnly.cuspOneMatrix` | 固定原 cusp-one 矩阵。 |
| 原系数 | `OriginalHolomorphicCuspFrames20261110.sieveCoeff` | 包含原频率幂规范化；无自由行识别假设。 |
| printed 系数 | `printedCoeffMap` 与 `printedCoeffMap_apply` | 字面 `sqrt ((2*j+1)! / (4*pi)^(2*j+1)) * sieveCoeff`；等式由定义成立。 |
| packet | `packetMap` 与 `packetMap_apply` | 同一任意有限 `J`、同一 `b`、原正号 `e(-A*n/N)`、原频率 `A*n`。 |
| oldspace 限制 | `(packetMap N j A J b).comp S.subtype` | 在同一实际子空间上评价实际 Fourier 泛函。 |

对应的既有实际源码路径为：

- `/workspace/scratch/acc6aae0afc9/b-oldspace/refs/Part3OriginalHolomorphicPeterssonSpace.lean`
- `/workspace/scratch/acc6aae0afc9/b-oldspace/refs/Part3OriginalHolomorphicCuspFrames.lean`
- `/workspace/scratch/acc6aae0afc9/b-oldspace/refs/Part3OriginalPeterssonPretrace.lean`

字面 printed 系数参照 `/workspace/scratch/acc6aae0afc9/b-oldspace/refs/Part3PrintedHolomorphicRegularNorm.lean`，生产模块没有为复用该公式导入其整条筛链。`printedCoeffMap` 直接由 `raw` 与原频率幂组成，再乘 printed 常数，因此没有经 `Rmap` 转换而遗漏 `(4*pi)^(j+1)` 的问题。

`printedCoeffMap_apply` 在频率零处也由定义成立，只服务于线性定义的完整性；实际 packet 推导仍保留 `0 < n`。这没有扩张原正频率应用范围。

## 2. 原经典参数的准确边界

公用声明 `holomorphic_oldspace_packet_le` 显式保留以下数据和原经典结论：

| 参数 | 准确内容 | 本轮是否构造或证明 |
| --- | --- | --- |
| `S`, `e` | 实际 Forms 子空间及其有限完整正交基 `OrthonormalBasis ι ℂ S` | 作为原 oldspace 数据给定；没有构造完整全谱分解。 |
| `f : τ → S`, `hf` | 有限 dilation 数据及 `∀ d, ‖f d‖ = 1` | 归一化结论显式保留，使用原 Petersson 范数。 |
| `ξ`, `hExpand` | `e i = ∑ d, ξ i d • f d` | 原有限展开显式保留。 |
| `lam`, `Λ`, `hlam` | 每个 dilation 的乘子及 `∀ d, ‖lam d‖ ≤ Λ` | 原 Hecke 因子界显式保留；没有假定最终 packet 能量界。 |
| `hABL` | 实际 `sieveCoeff` 的原未去相位逐频率 ABL 关系 | 原经典结论显式保留；去相位应用在本轮证明。 |
| `A`, `_hA`, `_hAN` | `0 < A` 与 `A.Coprime N` | 保留原应用范围；有限线性代数本身不需要再使用这两项。 |
| `J`, `b`, `hJ` | 同一有限频率集、同一任意复系数；每个频率正且与 `A` 互素 | 完整保留原局部 packet 条件。 |

`lam : τ → ℂ`、`Λ` 及对所有允许频率的 `hABL` 均在 `J,b` 之前固定。乘子不依赖频率 `n`，也不依赖随后选择的 packet。当前结论的损失仍显式依赖 `card τ`、`ξ` 和 `Λ`；它未声称得到跨 level、权、oldspace 或 `A` 的最终统一常数。

`hABL` 的实际类型是

\[
\rho_{f_d}(An)
 =\lambda_d\,e\!\left(\frac{(A-1)n}{N}\right)\rho_{f_d}(n),
\qquad n>0,\ (n,A)=1,
\]

其中 `ρ` 是同一实际 `sieveCoeff`、同一原 cusp-one frame。没有把 `packetMap A f = lam * packetMap 1 f` 或相对能量界放入公用前提。

当前 `f` 被要求满足实际空间中的单位范数、展开和原系数关系；代码没有另行证明它们确实来自整个原谱分解中的指定 dilation 构造。该来源实例仍属于后续实际全谱绑定，不能从本定理的参数名或所在空间自动推出。

## 3. 稿内有限推导正确性

记

\[
c_j=\sqrt{\frac{(2j+1)!}{(4\pi)^{2j+1}}},\qquad
L_A(g)=\sum_{n\in J}b_n e(-An/N)c_j\rho_g(An).
\]

### 3.1 实际线性与相位取消

`raw` 的复线性经过标量倍与有限和传给 `printedCoeffMap`、`packetMap`。因此原展开的系数是 `ξ i d`，没有复共轭。复内积中的共轭约定只出现在正交坐标与 Parseval 内部；`e.sum_repr` 给出的坐标直接经复线性泛函传出。

`original_dephase_cancel` 用原 `e_add` 与实数恒等式证明

\[
e(-An/N)e((A-1)n/N)=e(-n/N).
\]

`packetMap_of_original_abl` 在每个 `n ∈ J` 使用原未去相位系数关系，再实际执行上述抵消，推出

\[
L_A(f_d)=\lambda_d L_1(f_d).
\]

两侧保持原同一 `J,b`，没有改成系数绝对值之和，没有丢掉 packet 内的抵消，也没有引入 `J.card` 损失。printed 常数在两侧相同，其移动只用乘法代数。

### 3.2 有限 Cauchy–Parseval 比较

设 `B = ∑ i, ‖L₁(e i)‖²`。正交基完整性、有限 Cauchy 与 `‖f d‖=1` 给出

\[
|L_1(f_d)|^2\le B.
\]

再由刚证明的实际 dilation packet 恒等式及 `‖lam d‖ ≤ Λ`，有

\[
\sum_d |L_A(f_d)|^2\le |\tau|\Lambda^2 B.
\]

对原展开 `e i = ∑ d, ξ i d • f d` 使用同一线性泛函并应用有限 Cauchy，最后对 `i` 求和，得到公用结论

\[
\sum_i |L_A(e_i)|^2
\le |\tau|\left(\sum_i\sum_d|\xi_i(d)|^2\right)
\Lambda^2\sum_i|L_1(e_i)|^2.
\]

这正是本次准入的有限 oldspace 比较。`|τ|` 是有限 dilation 索引数，不是 packet 长度。所有展开均有限，不需要为线性泛函另加连续性或无穷级数交换前提。`Λ` 的平方比较合法：每个使用到的 `d` 都有 `0 ≤ ‖lam d‖ ≤ Λ`；空索引情形由有限和本身处理。

私有一般引理由公用实际 Forms/Fourier 定理消费。因此本轮有实际函数与原 Fourier 系数上的证明内容，没有仅提交一个未实例化矩阵引理，也没有用新的目标型前提转述待证结论。

## 4. 私有应用的原正号贡献

`checked_original_holomorphic_oldspace_cut` 直接调用公用实际定理。其结论展开为字面 Fourier 有限和，保留：

- 原正号相位 `e(-A*n/N)` 与 reduced 相位 `e(-n/N)`；
- 原 printed 系数常数 `c_j`；
- 原全纯加权计数贡献的系数 `1 / (2*pi)`；
- 固定权 `k = 2*j+2` 的原高度 cut `|k-1| ≤ V`；
- 两侧同一 oldspace、同一正交基、同一 `J,b`。

证明仅把已得能量比较乘以非负的 `1/(2*pi)`，并按相同 cut 分支；未落在 cut 内时两侧贡献均为零。没有改变 cutoff 端点，也没有把高度换成其他参数。当前应用的 `V` 可为任意实数，是有限条件式比较本身的有效范围。

该声明只验证固定 oldspace 的原正号全纯有限贡献。它没有证明该子空间已经与完整原 `RH` 索引及其测度逐项识别，没有完成整条谱测度的分解合并，也没有处理 Maass 全谱。原负号全纯行的零值与最终 signed-row 组装不在本次新增结论内。

## 5. 仍显式 OPEN 的原 S03/F041 义务

1. 把原经典 oldspace 分解、实际归一化 dilation 构造、展开系数和未去相位 ABL 关系实例化到当前参数，并与原 `RH` 的实际行逐项绑定。定理本体可作为原登记外部输入；其应用对象和归一化识别仍需准确接上。
2. 在原族上实例化 `card τ`、`∑ |ξ|²`、`Λ` 的界，得到统一 level/`A` 损失，完成原常数吸收与正确的量词顺序。当前有限乘积损失没有被宣布为最终 `CR`。
3. 完成其余原符号分支、Maass 部分和所有需要的实际 oldspace 汇总，保持原谱 cut、原权和原完整索引。
4. 将这些真实供应合并为原 `regularDiscreteMeasure` 上的完整 `hDiscretePacket`，再由已接受的连续部分拼装供应原 `ClassicalInputs.regularPacket`。
5. 在原 `f041RestrictedMedium_of_classical_spectral_inputs` 消费链中付清该实际离散输入。完整 S03/F041、其余原外部字段及其他原根义务没有因本次有限祖先而自动关闭。

这些剩余义务不要求把原外部谱定理本体纳入本轮证明范围，也不阻止本次已绑定实际 Forms/Fourier 的稿内有限推导成立。

## 6. 机器证据与审查职责

本审查员没有运行 Lean 或独立核验器。根节点已报告并负责归档：严格编译 **9/9 PASS**，独立 `leanchecker` **9/9 PASS**；实际私有应用的 type/value 闭包为 **55,762** 个声明，其中项目声明 **128** 个、项目模块 **14** 个，未解析声明 **0**，仅标准三个公理。

根节点报告生产 `proof4` 严格编译用时 **4.332 s**；应用 `app3` 严格编译用时 **4.052 s**，源码 SHA-256 为 `b59bc434805de8828b0902c4444767f752d782017c8e89c49786e2dfd2407f43`；审计程序 exit 0、用时 **25.226 s**。这些数据属于根节点机器回执，最终文件与对象身份以根节点归档为准。

机器通过与本次数学范围通过共同支持上述一个有限祖先；旧源重验和应用检查不另计新增完整公式或覆盖。

## 7. 文案一致性

生产文件先前的误导性“未假设任何系数恒等式”表述已修正为：没有自由的行识别假设，原 ABL 系数关系仍显式保留。该修正准确反映当前公用签名。

已复读 `ADMISSION.md` 的输入边界段，现已同步为“原逐频率 ABL 系数关系（保留 cusp-one 相位）”，与最终代码一致：原含相位系数关系作为显式经典输入，去相位取消及其有限 packet 应用由本轮证明。文案同步已完成，没有新增数学前提或证明范围变更。
