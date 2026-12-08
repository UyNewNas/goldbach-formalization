# 原 S03 全纯原子测度与有限 cutoff：有界准入审查

基线：`664bea4ff50795021dd9a25bc450833a406ba07b`。范围：主线 B，原 H 分量，同一 canonical 全权完整基在原有限高度截断内的 packet 比较。

## 1. 结论

**建议准入。** 同目录 `ADMISSION.md` 指定的是原稿内尚需的测度汇总与实际身份步骤：把已经接受的同权完整基 packet 比较，接到原 H 原子测度、原 `regularHeight`、原 `signedRow` 和原 `dephase` 的有限截断积分。

本轮必须实际证明积分与完整基有限和的身份、截断后的可积性、负号贡献为零，以及正号跨权求和比较。公用输入只保留原低层 oldspace 几何、展开、系数基数界及原 Hecke/ABL 关系；不得用各权或全 H 的目标能量界替代这些输入。

关键消费要求：`holomorphic_formsBasis_packet_le` 必须在新证明的正号分支中被逐权调用，作为证明值进入实际应用的依赖闭包。仅 import 上轮模块、只在声明类型或文档中提及该定理，不满足本轮目标。

本次仅为准入审查，新增 Lean 证明、编译、kernel 验收及 coverage 均为 **0**。后续若完成指定目标，只计 **1 个必要的稿内测度汇总/实际身份祖先**；不能据此关闭完整 H 经典实例、原 trace、Maass、最终统一 `CR`、完整 S03/F041 或 S1。

## 2. 有界依据与已付工作

本审查只使用：

- `/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/ADMISSION.md`；
- `/workspace/scratch/acc6aae0afc9/b-holomorphic-assembly-20261209/accepted/H_CONSUMER_REVIEW.md`；
- `/workspace/scratch/acc6aae0afc9/b-advance/PACKET_APPLICATIONS.md` 第 2、4 节；
- `/workspace/scratch/acc6aae0afc9/b-holomorphic-assembly-20261209/accepted/src/ImbalancedChen/Part3ActualHolomorphicPacketAssembly.lean`。

没有展开新的当前或历史源码，没有重建外部谱理论，没有编译或修改生产。

既有 H 消费者审查准确定位了同一 sigma 全权族、原 H 原子测度及下一测度适配。其关于“同权 oldspace 到完整基聚合尚未完成”的旧状态，应按上轮已接受的 `holomorphic_formsBasis_packet_le` 更新；该同权步骤本轮直接复用，不再作为新缺口或新数学计数。

原稿第 2 节提供全纯非正频率零延拓，第 4 节提供在相同非负谱权、相同高度截断下求和的稿内路线。当前差距是原子积分与有限截断能量之间的准确转换，不是原全权全纯谱或完整 Petersson 基不存在。

## 3. 必须保持的原实际对象

固定 `N > 0`，实际 H 标签为既有全权族的同一类型

\[
H_N=\sum_{j:\mathbb N}\operatorname{BasisIndex}(N,j+1).
\]

对 `h=(j,i)`，保持：

\[
k_H(h)=2j+2,\qquad
g_h=\operatorname{formsBasis}(N,j+1)(i),
\]

\[
R_H(\mathrm{one},h,n)
=\sqrt{\frac{(2j+1)!}{(4\pi)^{2j+1}}}\,
\operatorname{sieveCoeff}(N,j+1,g_h,\operatorname{originalFrame}(\mathrm{one}),n).
\]

这些是实际 family 和实际 Fourier 系数的定义或既有定义的直接应用，不得替换为任意函数族。`one=true` 的 frame 与 `cuspOneMatrix` 的识别以及与 `printedCoeffMap_apply` 的衔接，应由原定义证明；不能另加自由 `hRowsMatch`。

另一 cusp 继续使用原 `one=false`、frame 为 `1` 的同规范定义。当前 packet 比较只消费 `one=true`；不能因此把未证明的两 cusp trace 乘积规范化报告为已付。

令 `ι_H h = .inr (.inl h)`，其值域是原 `Index N M H_N`。本轮 H 测度必须恰为原 regularMeasure 的 H summand：

\[
\mu_H=\sum_{h:H_N}
\operatorname{ofReal}\!\left(\frac1{2\pi}\right)\,
\delta_{\iota_H(h)}.
\]

这个非负权仍在测度中。printed 系数内的 factorial / `4*pi` 常数不变，不得把 `1/(2*pi)` 再吸收到系数后重复计入。

可以先在 `H_N` 上处理加权计数测度，再经原嵌入推前；但最后必须证明与上述字面原 H summand 的等式，并把实际应用接回原 `Index`、cut、signed row 和 dephase。只完成一个与原消费者未识别的替代有限和，不能算完成本轮。

## 4. 精确积分身份与有限性

定义精确权集合

\[
K_V=\{j\in\mathbb N:\ |(2j+2)-1|\le V\}.
\]

它是有限集：`j≥0`，原高度等于 `2j+1`，所以在有限实数 `V` 下只保留有限多个 `j`；每个 `BasisIndex N (j+1)` 本身有限。可以用任何方便的自然数上界枚举，但必须保留原谓词筛选并证明成员资格等价，不能放大 cutoff、遗漏边界或增加权。

记 `C_V = spectralCut (regularHeight t k_H) V`，`L_A` 为上一轮实际 `packetMap N j A J b` 在相应权上的泛函。正号应证明精确身份

\[
\begin{aligned}
&\int_{C_V}\left|\sum_{n\in J}b_n\,
  \operatorname{dephase}(1,A,N,n)\,
  \operatorname{signedRow}(N,R_M,R_H,\mathrm{true},v,An)\right|^2
  \,d\mu_H(v)\\
&\hspace{1cm}=\frac1{2\pi}
  \sum_{j\in K_V}\sum_{i:\operatorname{BasisIndex}(N,j+1)}
  \left|\operatorname{packetMap}(N,j,A,J,b)
    (\operatorname{formsBasis}(N,j+1)(i))\right|^2.
\end{aligned}
\]

这里的 packet 表达式、频率整数转换及 `A=1` 的 reduced 表达式应与原消费者逐项一致。上式保留原同一有限 `J`、同一 `b`，没有按频率分片后丢失抵消。

### 可积性必须内部支付

所需结论是对 **`μ_H` 限制到 `C_V` 后** 的范数平方可积，等价地也可证明 cutoff indicator 对 `μ_H` 的可积性。有限 cutoff 只留下有限多个有限权重原子，且每个 packet 是复数有限和，因此可在内部支付。

不应为此增加公用 `Integrable`、`MemLp` 或 summability 输入；也不应先把 Bochner 积分的不可积默认值当成零而得到形式上空洞的比较。证明应包含真实的受限可积性，再使用适当积分等式。

不得由此声称未截断全 H packet 能量可积。原 `holomorphic_absolute` 处理不同的 trace 全权谱和；本目标不需要新建无限谱收敛理论，也无须重复该证明。

测度转换仍须支付实际所需的可测性、原子点与 cut 的身份、`ENNReal.ofReal` 的实数转换和有限支持求和。相关 typeclass 或局部实例是实现原对象所需的结构条件，不应转成新的数学外部字段。

## 5. 全权低层参数的准确范围

原 `Xi ≥ 0` 应在所有权、cutoff、packet 和相应谱参数之前固定。各权低层数据自然写成依赖于 `j` 的普通参数：

- 有限块索引 `ν j`、有限基索引 `ι j a` 与 dilation 索引 `τ j a`；
- `S j a : Submodule ℂ (Forms N (j+1))` 及每块完整 ONB；
- 实际拼接向量的 `Orthonormal` 和 `span = ⊤`；
- 原单位 dilation、展开 `ξ`、统一 `‖ξ‖ ≤ Xi`；
- 每块基数和 dilation 个数均不超过 `d(N)`。

这些分解数据固定于 `V,A,J,b` 之前。固定原 `A>0`、`A.Coprime N` 后，按每个 `j,a,d` 保留原 `lam`、`‖lam‖ ≤ d(A)` 及对所有允许正频率的未去相位 ABL 关系；`lam` 不依赖 `n,J,b`。随后才选择原 `s=±1`、高度 cutoff、任意有限 `J,b`，保留 `n∈J ⇒ n>0 ∧ n.Coprime A`。

这些参数不包含 packet 能量。它们作为原已登记经典结论显式保留，不等于本轮已构造其全 H 实例。公用签名不应新增 `RawInput` 记录或将原八字段接口改写。

## 6. 必须实际消费的证明值与最终局部比较

正号积分先用第 4 节身份改写为有限权和。在每个 `j∈K_V` 内，用本权原低层参数实际调用已接受的

```lean
holomorphic_formsBasis_packet_le
  Xi hXi N j ... A hA hAN ... J b hJ
```

得到损失

\[
D_H=\Xi^2d(N)^3d(A)^2,
\]

它与 `j,V,J,b` 无关。随后乘原非负 `1/(2*pi)` 并对 `K_V` 求和，再将 reduced 有限和还原成同一原 H 积分。最终是

\[
E_H^{+}(A;V,J,b)\le D_H\,E_H^{+}(1;V,J,b).
\]

有限权求和不引入 `|K_V|`、`V`、权维数或 `J.card` 因子。有限性证明可使用辅助界，但这些辅助界不得进入最终比较损失。

负号分支由原 H 行在非正频率处为零直接证明：在 `A,n>0` 下，`-An` 与 `-n` 均为负，原两侧 packet 在每个 H 原子上都是零。因此两侧 H 积分均为零，不需要新的全纯负频率输入。原相位和系数条件仍保持，不以修改行定义达成零值。

如用一个私有通用求和 helper 暂时接收逐权不等式，该局部值必须由上述实际定理构造；最终公用接口不得把 `∀ j, shellEnergyA ≤ D_H * shellEnergy1` 或完整 H 比较作为前提。实际私有原应用的 value 依赖核验应确认上轮定理经过正号分支被消费。

## 7. 路线必要性、拒绝条件与剩余义务

采用原 sum-Dirac 测度、精确 cutoff 与有限支持积分定理，是把既有实际同权供应接到原消费者的最小剩余步骤。它不需要恢复历史整条 regular-sieve 链，不需要重新证明有限 Cauchy/Parseval，也不需要重建全权无限谱收敛。

出现以下情形应停止并保留准确缺口：

- 需要以各权或全 H 的目标 packet 能量界作为新公用假设；
- 只能得到任意替代行族的比较，无法证明原实际 family、frame 或原 H 原子测度身份；
- 因可积性或 API 困难而偷偷加入未经授权的无限谱收敛前提；
- 为统一界让 `Xi` 依赖 `V,J,b`，或把权数与 `V` 因子藏入损失；
- 使用上轮定理仅作类型参数或 import，没有真实证明值消费。

本轮完成后，仍应明确保留：原全 H 低层经典数据的来源实例、与完整 trace 的同族两 cusp 规范绑定、Maass 部分、M+H 整体离散比较、严格正 `δ` 下的除数吸收与最终统一 `CR`、原八字段的完整实例以及 F041/F043、`hUpper`、S1 等原根义务。S04、S2 和数值覆盖不属于本轮。

H 比较即使已在 canonical family 和原 H summand 上成立，也只是 `regularPacket_of_discrete` 尚需 M+H 输入中的一部分，不能单独宣称已提供完整 `hDiscretePacket`。这些边界与当前 `ADMISSION.md` 一致，建议按该范围继续实施。
