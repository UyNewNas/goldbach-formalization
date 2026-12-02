# B6：F041 实际互素包平方质量恒等式验收

## 本轮结果

按 v0.1.6 校准后的“复用原证明优先、比较剩余成本”规则推进主线 B。
本轮闭合了 F041 谱估计链中的一个实际稿内算术步骤：**同一个实际 beta
系数的互素包平方质量，恰好分割原平方质量**。商变量、原来的两个相位、
实际 signed/dyadic/level 支撑及支撑外零延拓均已接入；最终两个新模块通过
真实编译、六项传递公理审计和独立模块内核回放。

**新增冻结 F 公式闭合数：0。新增 S1 变体闭合数：0。新数值证书 ID：0。**
这次完成的是 F041 的必要祖先；F041 的实际谱多项式估计和原 medium 结论、
F043 的真实 signed prime-product、hUpper 与主线 B 根仍 OPEN。

## 1. 固定来源及原证明复用

| 对象 | 本轮固定身份 |
|---|---|
| B 基线 | `9730e1cef9684cac60c29f892adae0ab0b2bac9d` |
| B 分支 | `codex/line-b-m001-actual-s1-20261201` |
| 原式锁 | `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` |
| 冻结手稿 | `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` |
| 源文件 | `paper/release-20261106/en/analytic-appendix.tex` |
| 手稿 blob | `7cf3bbb16cd8924565eb439e474e0674f04631da` |
| 相关标签 | `ana:beta-definition`、`ana:packet-coefficient`、`ana:spectral-polynomial` |
| Lean / Mathlib | Lean `4.33.0-rc1`；Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` |
| 活动阶段 | S1，b=3/4；本次证明是原式共享步骤，没有 b 专用重写 |

输入始终是原声明
`ImbalancedChen.Part3.M001.f041ActualBeta a k S i y p₁ t H p`。
它的当前源 blob 为 `f6192c2507899d25c7ad43422dbc72f043606aef`，SHA256 为
`4f26a3bc67c02c7133e70acb09e37f28e1e1daf0e79f584d56b600d5047d78d9`；
已核对当前固定 Git 源与所复用对象相邻源一致。旧本地 B3 阅读副本仅多一空行，
没有使用该旧副本冒充编译来源。

既有 `f041BetaKernel_eq_poisson`、
`f041W4SmoothBlock_eq_diagonal_add_poissonOffDiagonal`、矩形范数归一化与
`ExceptionalWeightGeometry.packet_power_cancellation` 继续复用。
F049 原全 b strict 质量在 B@9730e1c 已验收；canonical densityConstant 消费链
在 B@a87d67b 已验收。本轮没有把这些复用重新计为数学进展。

具体准入及成本比较见 [ADMISSION.md](ADMISSION.md) 与
[F041_reuse_and_mathematical_scope.md](F041_reuse_and_mathematical_scope.md)。

## 2. 本轮闭合的准确恒等式

令 A=|a.residue|>0。T 是原非零 beta image 的实际有限子集；本轮还直接定义并
在编译审计中实例化了原 signed/dyadic/level-coprime carrier：

\[
 Y\le |y|<2Y,\qquad Z\le z<2Z,\qquad (A,z)=1,
\]

同时固定 y 的正负号。以 q 表示原 signed key，定义

\[
 V=\{\nu:\exists q\in T,\ \nu\mid |q_1|,\
       \operatorname{PrimeFactors}(\nu)\subseteq\operatorname{PrimeFactors}(A)\},
\]

\[
 T_\nu=\{q\in T:\nu\mid |q_1|,\ (|q_1|/\nu,A)=1\}.
\]

现在已证明

\[
 \boxed{\sum_{\nu\in V}\sum_{q\in T_\nu}|\beta(q)|^2
       =\sum_{q\in T}|\beta(q)|^2.}
\]

V 是实际非零 key 的有限正除数并集。现有 `Nat.exists_dvd_pow_iff` 精确解释
其 smooth 条件为手稿中的 ν|A^∞；这里给出的 Lean 结论是这个真实有限载体的
求和，不把未写出的无限求和转换说成已验收。

### 唯一分解的数学内容

对每个正 u=|q₁|，在 u 的除数中选择 prime support 包含于 A 的最大 ν。
1 确保集合非空。如果 u/ν 与 A 仍有公素数 p，则 νp 是更大的合格除数，
矛盾。因此 u/ν 与 A 互素。另一分解 μ 的 smooth 性和余因子互素性，结合
现有幂整除与 coprime cancellation，分别给 μ|ν 和 ν|μ，得到唯一性。
这是真实算术分解，不是按任意选定函数分组。

### 原商变量、相位与零延拓

商映射 q↦(q₁/ν,q₂) 在 Tν 上有精确逆映射 (n,z)↦(νn,z)，故保持求和重数。
负号留在 beta 的整数 key 中；相位使用吸收该符号后的正谱指标 |n|。
实际全局系数定义保留逆像属于 T 的条件和余因子互素条件：

\[
 \beta_{T,k,\nu}(n,z)
 =\mathbf1_{(\nu n,z)\in T}\mathbf1_{(|n|,A)=1}
   \beta(\nu n,z)
   e\!\left(\frac{k_2\nu|n|}{4Y}+\frac{k_3z}{4Z}\right)e(-|n|/z).
\]

两个相位均是字面的 `Complex.exp (↑(2πr) * I)`；其模为 1。已证明该系数
在 ν>0 时于实际 quotient carrier 外为零，并在该 carrier 上与原 fibre
具有相同平方质量，最终得到

\[
 \boxed{\sum_{\nu\in V}C_\nu^2=B^2.}
\]

这里 Cν² 是上述实际系数在实际 quotient carrier 上的平方模和，B² 是同一
原 beta 在 T 上的平方模和。没有把平方质量再次当作范数参数送入 eq24Cost。
原 beta 先汇总原 label 的复权重、再取平方模；没有丢失干涉项或 label 重数。

余因子互素条件不可删：A=2、唯一非零系数位于 u=2 时，无此条件的 ν=1 和
ν=2 会重复计数。手稿中的 unrestricted Bν² 只可用于逐包上界，不能代替
这个精确分割。A=1、空 T、零系数及两个符号均被保留；原零 determinant
仍由既有 diagonal 分离处理。支撑外零定理显式要求 ν>0，排除了 ν=0 的反例。

## 3. 实际声明与编译接线

两个新模块均位于 `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/`；
此历史目录名不代表本轮源码仍未编译，验收状态以回执为准。

| 模块 / 声明 | 作用 |
|---|---|
| `P3BM001ActualSquareE2W4SmoothCoprime` | 唯一 smooth/coprime 正除数供应者 |
| `f041_existsUnique_smooth_coprime_divisor` | 真正存在且唯一的 ν，不增加新假设 |
| `P3BM001ActualSquareE2W4PacketMass` | 直接消费同一实际 beta、支撑、商变量和相位 |
| `f041ActualBeta_coprime_packet_mass_partition` | 原 actual beta 的有限互素分割 |
| `f041ActualCoprimePacketBeta_mass_eq_fibre` | 精确 quotient 重索引与两个原相位 |
| `f041ActualCoprimePacketBeta_eq_zero_of_not_mem` | 正 ν 的支撑外零延拓 |
| `f041ActualCoprimePacketBeta_total_mass` | 实际 packet 总平方质量等于原质量 |

审计文件直接以 `f041SignedDyadicBetaCarrier` 实例化全质量定理，未新增一个
重复项目包装声明。参见 [AuditPacketMass.lean](compiler/AuditPacketMass.lean)。

## 4. 验证证据和准确范围

最终验收 job：`f95c8746365a466995988c2a48514355`，exit 0，32.693 秒；
样本峰值 RSS 6,670,544,896 bytes。算术源首次编译在
`a7e1b2b7b4634268900d7688d22fc8d0` 通过，最终回放使用相同源码和对象。

| 检查 | 结果 |
|---|---|
| 两个新数学模块的真实编译 | PASS；最终 packet 源无编译诊断 |
| 实际 signed/dyadic carrier 消费实例 | PASS |
| 六个新公共定理的 `#print axioms` | 仅 `propext`、`Classical.choice`、`Quot.sound` |
| 两个新模块独立 `leanchecker --verbose` | 均出现对应 `replaying ...`，exit 0 |
| 项目声明依赖图 | 57 个可达声明、14 个模块；type 与 proof-value 边分别记录 |
| 新数学源禁止项扫描 | 无 axiom、sorry、admit、native_decide、unsafe |
| 独立数学审查 | PASS，绑定最终 source SHA |

最终 source/object SHA256：

| 模块 | Source SHA256 | Object SHA256 |
|---|---|---|
| SmoothCoprime | `5a8e319effbb62accb69d9272a1998999ddf5946d57c152109d249fc7568a14a` | `d24712c7a2819c77276b5641e2312e6ac466788846d84e027bc7f8e59de1dd20` |
| PacketMass | `e14c89e6ce1e06fc4d9c9c6742ee15b4058536b1567851dc6c15d310fe221dc9` | `cff2004b51d9672a61b562900f5edf6e042e99c60dbdbd78d67c31ad8511ef95` |

原导入环境复用既有验收对象，记录实际加载对象路径、指纹及可找到的相邻源。
这是新模块的独立回放，不是整个项目、Mathlib 或全部稿外输入的全新 clean build。
详见 [回执](compiler/final_verification_receipts.json)、
[声明图](compiler/packet_declaration_graph.json)、
[实际加载对象](compiler/reachable_project_module_objects.json)、
[独立审查](F041_packet_independent_review.md)。

诊断历史保留：首次 API 探测以 4 GiB 被内存限额终止，随后使用 10 GiB；
两个 API 探针含不存在的候选名字，仅作诊断，未计为证明通过；首次 phase
版本因 pair projection 未化简而留下条件表达式，改成显式展开和门条件后通过。
后续为真实 T mask 和支撑外零定理更新了最终源。没有用旧对象遮盖失败版本。

## 5. F044：更准确的原证明复用路线

另行有界审查 A@`ffa1886656a1bd9f47dde64fdddccabf60fbe898`，找到了真实深层
`P1Full87ActualTaggedCoefficient.rho`。下一步应直接消费其已有构造性质：
`P4AUpperTaggedBetaAttachment.rho_abs_le_one` 与
`P1Full87ActualTaggedSupport.data_physical_range`。
后者给实际非零系数 q<N^(599/1000)，足以得到 B5 算术只需的 q≤N。
因此 compact rho=deep rho 不是必经任务；新建一般 M 系数包装也没有必要。

沿 A 已记录的 type/value 声明图，三个根合并涉及 1435 个项目声明、81 个模块，
只碰三个尚未完成来源对应的模块：`P1HistoricalFifthOriginalByteLiteral`、
`P4AOriginalSavedSixthArchive`、`P5OriginalFifthPhysicalRange`。
若再固定到原 sourceData 字面实例，还需核它自己实际触及的来源；不能把泛 d
的性质当作该精确原实例已经验收。

本轮对当前 B6/P2 导入路径及 A 记录的确切路径作了只读指纹检查：**12 个对象
完全匹配、59 个在这些路径缺失、10 个仅有不同指纹**。不同指纹本身不证明
数学不兼容，也不提供来源对应证据。这不是全机器不存在的结论，更不是 A
根全部 34 项都要迁移的理由。三项具体来源中还包括约 591.6 MB 的历史 archive
对象和原数据载荷，未将其重验成本当作零。

该候选路线仍需精确来源恢复、同 W 的有限 limsup 到 eventual mass 的适配、
固定有限 marked/switching 家族的原量词接线。B5 现成算术和 power-error 预算
继续复用。没有在本轮把这些只读发现计为 F044 的数学闭合。
详见 [F044_frontier_review.md](F044_frontier_review.md)、
[实际来源切集](F044_consumed_source_cut.json)、
[P2 可用性指纹](compiler/deep_rho_p2_availability.json)。

## 6. 前后阻塞集、根状态与下一必要步骤

| 任务 | 状态 |
|---|---|
| F041 实际互素包平方质量、原相位及零延拓 | **必要祖先 MATH_CLOSED；COMPILED / DEPENDENCY_AUDITED / KERNEL_REPLAYED** |
| F041 原实际谱多项式与 medium 结论 | **OPEN** |
| F043 同一实际 rho / W 的 signed uniform PP | **OPEN** |
| F044 原深层筛权与全部实际族 | **OPEN；已确定直接原策略复用方向及具体来源切集** |
| F049 原全 b strict 质量 | **复用既有 SOURCE_CLOSED；本轮新增计数 0** |
| F045、F050–F051、hUpper、主线 B 根 | **OPEN** |

本轮前后的真实差集只有：实际 coprime packet 分解、商重索引、原相位平方
质量和支撑零延拓，从纸面/候选推进为指定环境中验收的必要祖先。
真正未支付的 F041 分析切集仍包括实际振幅的 Fourier 分离、共同 m 区间和
phase、原 cusp/packet 身份对实际 signed 数据的适用性、regular/exceptional
谱范数及谱壳/除数损失的 x^ε 预算、返回最强实际谱多项式及 medium 终结。

下一必要任务应直接针对这个实际谱估计切集，或在 F044 的精确来源可恢复时
完成原深层系数的直接实例化。不得继续重复证明这次的分割、旧矩形归一化、
F049 或 K 参数接口来代替困难分析。已有 scalar Eq24→Eq25 仍只是标量推导，
不能把它当作实际谱范数供应者。
