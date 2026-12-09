# 主线 B 外部输入锁定与调用规范（2026-12-07）

**本文件是 B 线后续推进的第一读取入口。** 根据用户本轮授权：外部已知定理的证明本体不纳入重复形式化任务；已有 Lean 证明直接复用；尚无已验收 Lean 供应者的原稿经典输入，使用已有精确类型作为显式参数。稿内适用性、原实际数据身份、所有数值和误差预算、从外部输入到最终结论的推导仍属 B 线。不得把稿内未证命题移至外部输入。

- 固定工作基线 `1b9847fe13adcb4843c3432da8d4f07d081b9d3a`，分支 `codex/line-b-m001-actual-s1-20261201`；S1 b=3/4；保留 1106 冻结原式和 S2。仅 B 线。
- 冻结稿 [analytic-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L942) 和 [coefficient-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex#L494)。公式锁 short@3d34cbc3cd9982c6664e3666f6edf6299f45a458。
- 机器可读 [B_EXTERNAL_INPUTS.json](B_EXTERNAL_INPUTS.json) 保存八项原结构字段的完整 Lean 源类型、原 blob、文献定位、调用条件和状态。它是登记表，不是生成新公理的文件。

## 2026-12-09 用户优先级修正：集中原 F041 真实非对角谱估计

后续 B 线优先处理原 signed packet、同一实际谱族和跨 cusp 的非对角谱估计。
当前 Maass oldspace 能量拼装候选暂停，未通过严格编译、未验收、未提交；
不再为已经解决的对角、有限 Cauchy–Parseval、区间补全或纯汇总步骤增加引理。
此前已验收证据保留，条件性祖先不得计成 F041 非对角估计或根闭合。

原 f041ActualFullCusp_packet_estimate_of_native_classical_losses 及其 F041 消费者
已有条件证明。当前优先核对的实际 cut 是同一谱族上的 sourceTrace 最后几何等式、
regularSieve、exceptionalFixed、exceptionalAverage；test、packet 等原条件也仍须
按原合同真实供给。本轮有界复用核查未找到可以直接支付上述完整谱输入的新供应者。
不把相同的待证估计换名为 raw 假设，不扩入已登记外部定理的证明本体。

原变换后的 trace 没有另一个待补独立对角项，包括 z=1、m=n。
下一项只在能直接减少上述真实非对角 cut 时准入。原八字段、外部登记、
冻结公式及 S1/S2 边界不变。本次方向修正的 Lean／编译／必要祖先／F041／S1
新增验收均为 0。

[真实目标、复用边界与暂停记录](evidence/f041_offdiagonal_priority_20261209/README.md)

## 2026-12-09：原 regular packet 汇总与统一 CR 已接入 F041 验收

`regularPacket_of_maass` 复用已验收 canonical H 与连续谱供应者，支付原 H
系数的 level-subpower 损失、约数吸收及原 M+H 正测度相加。私有实际应用
由仍显式的 Maass-only 界与原 H 低层经典适用条件构造原
`ClassicalInputs.regularPacket`，实际调用既有
`f041RestrictedMedium_of_classical_spectral_inputs`。
原符号、同一 J,b、去相位、谱权与截断保持不变，统一常数在所有 level、
谱数据与 packet 参数之前选择。

两个目标的 strict 成功记录已按最终源／对象验真：生产复用相同字节的
既有记录，私有应用本轮新编译；本轮独立 kernel **2/2**。
实际 type/value 闭包 **94,961** 声明，项目 **4,381** 声明／**377** 模块，
未解析 **0**，仅标准三公理；**12** 条必要 value-only 路径、**7** 组有序
消费链、8 条可选别名实际路径及 **8** 项既有源／对象绑定通过。
旧依赖重编 **0**。
四个真实 `.olean/.ilean` 对象完成归档，逐文件哈希与新目录恢复导入通过，
恢复 **16.0684 秒**。该增量继续依赖精确匹配的父缓存，未重复打包父对象。

只新增 **1 个必要稿内汇总祖先**。原实际 Maass packet、统一 H
oldspace/Hecke/ABL 实例、其余经典输入与 native 几何 trace、Above signed
remainder 及剩余实际 hUpper 供应仍 OPEN；完整 S03/F041/F043/hUpper/S1
及数值覆盖新增闭合均为 **0**。原八字段、外部登记与 S2 不变。

[本轮精确范围、实际消费与对象验收](evidence/f041_regular_packet_20261209/README.md)

## 2026-12-09：原 sourceTrace 的 H 全标签归一化与谱和已验收

同一 canonical `Σ j, BasisIndex N (j+1)`、原 printed 行与两个 observing
cusp 上，新增 `holomorphic_trace_sum` 支付原 H 加权范数可和及加权谱和。
正 mark 的原子乘 `1/(2*pi)` 精确等于 `basisTerm N n m`；一般正整数
mark 接到原 `holSpectrum N n m.natAbs`，负号由原 multiplier mask 归零。
全标签绝对可和直接消费现有 `holomorphic_absolute`，再作 sigma 重排。
主定理没有新增行匹配、目标能量、可和性或完整 trace 假设。

唯一私有应用用上述两项构造原 `sourceTrace` 并调用 `termwise_trace`，
保留原 Maass 加权可和、native 连续项逐 cusp 可积和完整 native 几何
trace 等式。原 H 经典 packet 实例、Maass、M+H、最终 CR、完整
S03/F041/F043/hUpper/S1 仍 OPEN；本轮不形式化外部谱定理本体。
原八字段与 `B_EXTERNAL_INPUTS.json` 字节不变。

六模块 strict/kernel **6/6**（其中四个为原字节恢复），26 个既有对象
独立 kernel **26/26**。实际消费闭包 **82,131** 声明、未解析 0、标准三公理；
**18** 必需 value-only 路径、**5** 观察项实际路径、**35** 项源／对象绑定
均通过。38 个真实对象的归档哈希与 fresh restore 通过，恢复 4.4307 秒。
只计 **1 个必要稿内 H trace 绑定祖先**；旧恢复和缓存复核不计新数学，
完整根及数值覆盖增量 0。详见[本轮范围与验收](evidence/f041_holomorphic_trace_20261209/README.md)。

## 2026-12-09：S03 原 H 原子测度与全权有限截断汇总已验收

新的 `holomorphic_packet_integral_le` 在既有 canonical
`Σ j, BasisIndex N (j+1)` 和原 printed 行上，内部证明原 H 原子测度
的受限可积性及原 `|k-1|≤V` cutoff 的完整基有限求和身份；原 `1/(2*pi)`
保留。正号逐权消费已验收完整基比较，负号由原 row 非正频率零延拓归零，
统一损失为 `Xi^2*d(N)^3*d(A)^2`。没有输入目标型能量界、可积性或自由行匹配。

原实际几何、单位 dilation、展开、统一 Xi、约数基数和 Hecke／ABL
低层事实继续显式。完整 H 经典实例、原全谱 trace 同族绑定、Maass、
M+H 合并和最终统一 CR 仍 OPEN；本轮不扩展到这些外部证明本体。
原八字段及 `B_EXTERNAL_INPUTS.json` 字节保持不变。

strict/kernel 各 **2/2**，完整闭包 **67,706** 声明、未解析 0、标准三公理；
**23** 条必需证明值消费路径、2 个可选别名实际路径、9 项缓存绑定均通过。
旧依赖重编 0；四个真实对象的归档哈希和新目录恢复导入通过。
仅计 **1 个必要稿内 H 测度汇总祖先**；完整 H/S03、F041/F043/hUpper/S1
及数值覆盖增量 0。详见[本轮范围与验收](evidence/f041_holomorphic_packet_measure_20261209/README.md)。

## 2026-12-09：S03 同权完整原 formsBasis 的有限聚合已验收

在原实际 Petersson 空间内，新的 `holomorphic_formsBasis_packet_le`
逐块消费已验收的 `holomorphic_oldspace_packet_le`，内部证明完整基能量
不变性，再以原低层系数、基数与 Hecke 界得到 `Xi^2*d(N)^3*d(A)^2`。
公用结论两侧均为既有 `formsBasis N (j+1)`；私有应用保留原 printed 行、
`1/(2*pi)` 及 `k-1` 截断。没有块数/J 因子或输入目标型能量结论。

原完整分解的正交/张成、单位 dilation、展开、统一 Xi、原 Hecke/ABL
实例仍是同一经典输入的低层事实；本轮没有新字段或新外部公理。
严格编译和独立内核各 2/2，通过 66,514 声明完整闭包与 14 条实际证明值
消费路径；旧依赖重编 0，四个真实对象的新目录恢复导入和哈希核对通过。
仅新增一个必要固定权稿内祖先，完整 H/S03、
F041/F043/hUpper/S1 与数值覆盖增量 0。

跨权 `holSpectrum` 的既有供应已定位；与原 H/k/RH 和测度的完整识别、
全局经典实例、跨权与 Maass 聚合和最终统一 CR 仍 OPEN。
详见[完整基聚合验收](evidence/f041_holomorphic_packet_assembly_20261209/README.md)。

## 2026-12-09：S03 实际全纯 oldspace 的有限稿内推导已验收

公共 holomorphic_oldspace_packet_le 作用于原实际
OriginalHolomorphicPeterssonSpace20261112.Forms N (j+1) 的子空间，
使用未缩放 Petersson 内积和原 cusp-one printed Fourier 系数。
在原归一化 dilations、系数展开及逐频率 ABL 系数关系/Hecke 乘子界之下，
证明原同一 J,b 的有限 Cauchy–Parseval 范数比较；没有把待证 packet
能量界作为前提。原 ABL 关系保留 cusp-one 相位，取消步骤在 Lean 中证明。

私有实际应用保留原 1/(2*pi) 权重及 k-1 高度截断。9/9 strict/kernel
通过（7 个为原样旧源恢复）；应用 type/value 闭包 55,762 个声明、
零未解析引用、标准三公理。新增一个必要有限范数祖先；旧源重验不计新数学。

本增量不实例化全部 M/H 谱族，不关闭 hDiscretePacket，也未接入完整
F041 根。原实际谱标签/oldspace/Fourier/Hecke 绑定、统一系数界实例与
全谱合并仍开放；原八字段及 JSON 登记状态保持 OPEN_OR_PARTIAL。
完整 F/S1 和数值覆盖增量为 0。详见[有限范数验收](evidence/f041_holomorphic_oldspace_packet_20261209/README.md)。

本节修正前轮过严的实施门槛：外部谱定理本体不扩入范围；其已登记的精确
低层结论可以继续显式保留，稿内实际 Fourier 线性、相位取消和有限范数
推导应直接证明。后续不可重复本轮已付步骤，也不可将它记成全谱供应。

## 2026-12-09：S03 剩余 M/H 的实际 oldspace 绑定仍未定位

本轮三项有界审查共读取 16 个不同源，并锁定原消费者
`regularPacket_of_discrete` 的同一 `hDiscretePacket` 前提。在这些源中，
尚未找到原 M/H 指标、正交 oldspace、normalized dilations、原 Fourier 行
及已登记 ABL 结论之间的完整实际绑定。本结论只覆盖所列固定源码，
不声称全仓不存在供应者。实际全纯空间、完整基和 Gram 已有源实现，
不应据此启动它们的重复构造。

当前还须区分：绝对 regularSieve 能量与 S03 相对 packet 能量；异常
Laplace gap 与有限素位 Hecke bound；连续分量的 δ≥0 与离散约数吸收
所需 δ>0。原实际消费者已满足后一严格正条件，约数吸收直接复用。

本轮未修改 Lean、原八字段或外部输入登记；没有新增编译、kernel、
必要祖先、数值覆盖或完整 F/S1 闭合。前轮连续谱验收不回退、不重计。
精确资料见[实际绑定有界审查](evidence/f041_discrete_packet_binding_audit_20261209/README.md)。

## 2026-12-08：S03 的实际连续 packet 分量已在 Lean 中支付

原任意 J、同一 b、两符号和完整 Parameters cusp 族的 printedR 能量现有
点态 d(A)^2 界。它从实际 principal/character 系数、完整有限 Gram 和已有
临界线幅度界推出；原相位及所有互素条件保留。原 regularSieve 的 MemLp
子句只供可积性，积分仍使用原 dt/pi 和 |t|≤V。

公共 regularPacket_of_discrete 没有连续 packet 假设。固定指数 7/32
给出统一 D，在全部谱族/level/packet 之前选 C=max CR D，结合原仍显式的
Maass＋全纯离散 packet 界，得到原完整 regularPacket 类型。原八字段
ClassicalInputs 的源码、类型和正式 OPEN_OR_PARTIAL 状态保持；这不是
另立外部输入接口，也不宣称原离散外部应用或共同实际谱族已绑定。

私有实际应用构造原 ClassicalInputs 并调用原 F041 根，同时复用前轮
sourceTrace_of_classical_bounds。四个目标 strict/kernel 通过；type/value
闭包 91,221 个声明，未解析 0，标准三公理；18 条实际 value 路径确认消费。
详见[连续 packet 数学与验收](evidence/f041_continuous_packet_20261208/README.md)。

此处计入一个必要稿内连续谱分量。完整 F041/F043/hUpper/S1 和数值覆盖
增量均为 0，原 Above(H_N,D_N) signed tail、其余原字段和 S2 保留。
下述此前 SOURCE_ONLY 审计按原时间保留，本分量不再重复计入未付。

## 2026-12-08：S01 的三项收敛已由原 S05/S08 在 Lean 中推出

原 sourceTrace 中 Maass/hol 加权 Summable 和逐 cusp nativeContinuous Integrable
已经由原 test/sieve 的精确内容证明；T^δ、0≤δ≤1/4、原 rows、正测度、dt/pi 与
连续 /4 全部保留。J/K 乘子可测性已独立支付，公共供应者没有新增可测性或可积性
假设。原 trace 最后等式仍是原稿已登记外部输入。

验收应用独立接受原七字段和该等式，构造原 ClassicalInputs 并实际调用原 F041
根。两个准确目标 strict/kernel 通过；传递 type/value 闭包 91,112 个声明，
未解析 0，标准三公理。详见[收敛实际应用验收](evidence/f041_trace_convergence_20261208/README.md)。

此处闭合的是一个必要稿内收敛推导，覆盖三项条件。原八字段类型、正式
OPEN_OR_PARTIAL 状态及共同实际谱族的绑定义务保留；完整 F041/F043/hUpper/S1
未闭合。其后各轮 SOURCE_ONLY 历史记录按原日期保留，不再将本子项重复计入未付。
新增完整 F/S1 公式与数值覆盖均为 **0**。

## 2026-12-08：原 Maass B15 的全正高度 Fourier 行供应已验收

同一原 quotient U 的 imaginary K 分类已由 y>Y 延伸到全部 y>0，并以
R=rho/2 精确对齐原 orderRadial。验收应用复用旧实阶分支，在固定
basis/U/lambda 后、全部算术分块之前选择一组 R，实际调用原 Maass 异号
B15。严格编译、独立 kernel 与 84,943 声明的 type/value 闭包均通过；
公理仅标准三项。详见[本轮实际应用](evidence/f041_maass_fourier_global_20261208/README.md)。

该结果保留原 basis/hBasis 以及 native C²、周期和 PDE 条件。它只供应此
局部 B15 应用的 hFourier；完整实际特征基、holomorphic/其余符号的
sourceTrace，以及与八字段共同谱族的绑定仍 OPEN。当前 F041 production
根未因此消费新供应者；原八项正式状态仍为 OPEN_OR_PARTIAL。
本轮不重复文献本体，新增完整 F/S1 公式与数值覆盖均为 **0**。

## 2026-12-08：S01/S02 原 trace 与谱隙的源层应用已完整核对

原 `trace` 的两符号、原 cusp 矩阵相位、全纯常数、连续 `/4`、
异常标量、正号中心值、等指标项及有限 level 筛选已逐项对齐。
它要求的两项绝对可和与逐 cusp 可积性，由已有 S05/S08 的单点能量、
高尾和可测性支付；实际 `0<δ≤1/4` 时，谱壳界
`T^(-1/2+δ)+Y₀*T^(-1+δ)` 可求和。
原 `gap` 直接应用 Kim–Sarnak 原文紧随 Proposition 2 的 congruence
subgroup 几何推论，严格上界来自同一异常标签；旧 tau 转换直接复用。
详见[完整应用与现有 B15 supplier 的真实边界](evidence/f041_trace_gap_applications_20261208/README.md)。

至此八项原输入均有 **SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED**
的源层应用记录；本轮新增其中 S01/S02 两项。八项正式状态仍为
`OPEN_OR_PARTIAL`。没有新 Lean 证明项、编译、kernel 验收、数值覆盖或
完整 F/S1 根闭合。实际谱族及原结构值的 Lean 绑定、实际 `hAbove` 和
其余原 hUpper 前提仍 OPEN；不再重做已完成的八项源层审计或稿外定理本体。

## 2026-12-08：S05–S07 原大筛三字段的源层应用已完整核对

已核对原 `regularSieve`、`exceptionalFixed`、`exceptionalAverage` 的
实际范围：原两 cusp 和归一化、有限零延拓、正负号、全纯 `k-1` 截断、
局部 `MemLp`、`1/2` 端点、异常权、共同完整区间/相位和有限 level 限制。
常规谱取 `K=V+1≤2V`，以固定常数支付原 `(zLV)^δ`；异常两项直接取
原定理的 `ε=δ`，避免误用 `zL≥1` 或 `QN≥1`。
现有 `classicalMScale`、`classicalLevelScale`、共同区间及权延拓保持原样。
详见[完整应用、复用声明和端点核对](evidence/f041_sieve_applications_20261208/README.md)。

三项记为 **SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED**，正式状态
仍为 `OPEN_OR_PARTIAL`。没有新 Lean 证明项、编译、kernel 验收、数值覆盖
或完整 F/S1 根闭合。真实谱族绑定、原结构值构造、S01/S02 和实际 `hAbove`
均未由本次记录解除；原八字段及外部本体边界不变。

## 2026-12-08：S03/S04 原 packet 两字段的源层应用已完整核对

已沿冻结稿的单个 coprime packet 范数论证，核对原 `regularPacket` 和
`exceptionalPacket` 的任意有限支持、同一系数、同一去相位及统一常数。
ABL Lemma 3.1 在原 cusp `1`、`(A,z)=1` 下给出 `K=1`；(3.3) 的有限
packet 范数比较给出 `C*d(z)^3*d(A)^2*A^(7/32)`，对实际严格正的 `δ`
吸收到原 `(z*A)^δ*A^(7/32)`。不引入区间长度因子，不要求所有 dilation
共用一个 Hecke 特征值。原连续测度转换及异常 `W≥0`（含零）均已核对。
详见[完整应用推导和源身份](evidence/f041_packet_application_20261208/README.md)。

两项记为 **SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED**。
正式 `application_status` 仍为 `OPEN_OR_PARTIAL`：实际谱族的 Lean 绑定及
原八字段结构值尚未构造。没有新 Lean 声明、编译、kernel 验收或完整 F/S1
根闭合；原外部本体边界、S08 已有源推导和实际 `hAbove` 状态不变。

## 2026-12-08：S08 原普通测试的源层应用已完整核对

原 `test` 的低段与全尺度高尾现在都有统一的源层应用推导，可取共同
`J₀ = 4`。小尺度使用 Drappeau 原文所引 BHM Lemma 2.1 的导数参数
`Z = 2*(1+|ell₀|)`、固定 17 片支撑分割和原含等号门限；
中间尺度与低段复用既有四阶应用。常数在全部实际模式、尺度和谱点之前固定，
包括泛型全纯零阶边界。详见[完整推导](evidence/f043_above_direction_audit_20261207/ORDINARY_TEST_REUSE_AUDIT.md#10-2026-12-08-续推补齐小尺度高尾的原输入应用)。

记录为 **SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED**：
原八字段合同、外部定理本体边界及 S08 的正式 `OPEN_OR_PARTIAL` 状态保持不变。
没有新 Lean 证明项、编译或内核验收；其他原输入、同一谱族绑定、实际
`hAbove`、F041 和 S1 根未因这项推导关闭。原小尺度对数问题不再列为未解决的
源层适用性缺口。

## 当前续推校准（2026-12-07）

已完成[原 tagged 上界接线](evidence/f045_tagged_above_upper_20261207/README.md)：同一个选择式 width 同时消费原 exact-zero coprime correction 与当前 Above PP 供应者，直接构造旧 same-rho 上界的 `hSmooth` 前提。P=3 的 Above 输入为 `C_A*N/log^17 N`，原 log¹⁴ 损失支付后得到 log³ 精度。新定理保留 same actual `hAbove`、majorant、density、active cap、history/参数条件及原 ClassicalInputs；它是条件接线，不是新的解析估计或无条件 `hUpper` 闭合。一个新目标已 strict/kernel/type-value closure 通过；完整 F、S1 根和数值覆盖增量均为 0。

已完成[实际余项与供应者方向审计](evidence/f043_above_direction_audit_20261207/README.md)。当前 `modeHighRemainderAbove` 的统一对数节省仍 OPEN；原 Full87 witness 已排除在其明确参数范围内用现成 Medium gates 覆盖全部保留大模数。不要重做该障碍证明或把 cover 作为免费假设。F041 实际正号中心延拓、支撑与 jets 已有供应者并进入原 multiplier；缺少的是原 `test` 字段统一常数的实际实例化，不能用固定测试后的常数替代。

此前方向审计的 PaperLib 有界检查只有两个固定版本候选，均因实际类型或范围不匹配而拒绝；没有上游移植、依赖公理验收或新外部输入。该次方向审计的数学、编译、数值覆盖及完整 F 闭合增量均为 **0**。下述原八字段合同及外部证明本体边界不变。

## 1. 唯一经典谱输入接口

直接复用 [P3BM001ActualMediumClassicalSpectralReturn.lean](ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean) 中的 `ImbalancedChen.Part3.M001.F041Drappeau20261203.ClassicalInputs`，Git blob `3176576378d6e4c145794a96984889b78229c589`。不创建第二套 ClassicalInputs，不重写已验证的消费者，不构造假谱族。

| ID | 原字段 | 原稿经典输入 | 状态 |
|---|---|---|---|
| B-EXT-S01 | `trace` | [Drappeau Lemmas 4.3, 4.5; Pascadi Proposition E, (3.24)–(3.27)](https://doi.org/10.1112/plms.12022) | 源层 signed trace/归一化/绝对收敛已核对；Lean 绑定与验收仍 OPEN_OR_PARTIAL |
| B-EXT-S02 | `gap` | [Kim–Sarnak Appendix 2, Proposition 2](https://doi.org/10.1090/S0894-0347-02-00410-1) | 源层同一异常谱隙应用已核对；Lean 绑定与验收仍 OPEN_OR_PARTIAL |
| B-EXT-S03 | `regularPacket` | [Assing–Blomer–Li Lemmas 3.1–3.2, (3.3)](https://arxiv.org/abs/2005.13915v1) | 源层同系数/去相位/常数已核对；Lean 绑定与验收仍 OPEN_OR_PARTIAL |
| B-EXT-S04 | `exceptionalPacket` | [Assing–Blomer–Li Lemmas 3.1–3.2, (3.3); Kim–Sarnak](https://arxiv.org/abs/2005.13915v1) | 源层 packet 与全部 W≥0 权已核对；Lean 绑定与验收仍 OPEN_OR_PARTIAL |
| B-EXT-S05 | `regularSieve` | [Drappeau Proposition 4.7; Pascadi Lemma H](https://arxiv.org/abs/2404.04239v3) | 源层符号/截断/局部 L²/常数已核对；Lean 绑定与验收仍 OPEN_OR_PARTIAL |
| B-EXT-S06 | `exceptionalFixed` | [Pascadi Theorem A, (1.4)–(1.5)](https://arxiv.org/abs/2404.04239v3) | 源层固定权/负号/端点已核对；Lean 绑定与验收仍 OPEN_OR_PARTIAL |
| B-EXT-S07 | `exceptionalAverage` | [Pascadi Theorem J](https://arxiv.org/abs/2404.04239v3) | 源层共同相位/完整区间/level 限制已核对；Lean 绑定与验收仍 OPEN_OR_PARTIAL |
| B-EXT-S08 | `test` | [Pascadi Lemma D, (3.20)–(3.21)](https://arxiv.org/abs/2404.04239v3) | 源层低/高应用已完整核对；Lean 实例化与验收仍 OPEN_OR_PARTIAL |

上述八个字段的类型已经参与 F041 的已核验条件证明。外部定理证明本体不在本轮或后续 B 线工作范围内；不把已发表结果重新证明一遍。**登记不是文献陈述与 Lean 类型完全等价的自动证明，也不是八个假设已经实际成立。** 尤其 `trace`、`test` 和 packet/sieve 字段包含本项目归一化及实际适用性，仍须分清原外部定理结论与稿内桥接。完整类型取自固定源码，详见 JSON；不得在引用时扩大、削弱或删掉条件。

同一真实 level z、平凡特征、cusps infinity / 1、Maass/holomorphic/continuous/exceptional 数据必须共享。正测度保留 1/cosh(pi*t)、1/(2*pi)、dt/pi。所有共同频率区间、符号、相位、谱权、coprimality 与常数先后顺序保留。已验收异常测试界无需重证；实际正号中心值与穿孔极限也已证明，且原 multiplier 已直接使用该延拓。支撑、端点 jets 与实际联合预算直接复用；统一常规测试界的源层适用性已由上述 2026-12-08 推导核对，原 Lean 输入构造/绑定及正式验收仍 OPEN_OR_PARTIAL。详见 ordinary test 审计第 10 节。

使用模式（接口示意，不是新 Lean 文件）：在现有 F041/F043 消费者的参数列表中传递原 `hClassical : ClassicalInputs ...`，调用 `f041RestrictedMedium_of_classical_spectral_inputs`；继续传递相同对象至 Singleton/Joint、实际 tagged smooth 消费者。不能用 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、选择任意谱族、结论型结构字段或隐藏 premise 替代。已经存在的 `hClassical` 是显式输入，非新增公理。

## 2. 已有 Lean 供应者优先复用

| ID | 工具 | 复用入口 | 范围限制 |
|---|---|---|---|
| B-EXT-R01 | ordinary prime Bombieri–Vinogradov | [已有验收记录](evidence/f086_retained_moving_actual_mesh_20261206/recovery/slava-joint-singleton-bv-20261207/README.md) | 真正的 sqrt(x)/log^B x 范围及原互素最大误差；不得用于整个三因子或 Full87 大模数。 |
| B-EXT-R02 | prime-number theorem and weighted reciprocal-prime Mertens | [已有验收记录](evidence/b5_f049_coprime_20261202/README.md) | 复用已验收严格原质量供应者；一般二维 F048 不由一项质量自动推出。 |
| B-EXT-R03 | classical multiplicative large sieve / divisor means / character orthogonality | [已有验收记录](evidence/f043_low_conductor_finite_20261207/README.md) | Kedlaya Theorem 18.2 的经典大筛范围；复用已证实际有限估计；本轮已验收实际 modeLowRemainder 统一支付与精确大小导子分解，见[应用验收](evidence/f043_low_high_conductor_20261207/README.md)；同一高导子余项的完整物理模数 `q ≤ floor(N^(191/384))` 已支付，见[子范围验收](evidence/f043_high_conductor_subhalf_20261207/README.md)；更大模数仍 OPEN，不代替谱大筛。 |
| B-EXT-R04 | complete Kloosterman Weil bound | [已有验收记录](evidence/f041_original_all_cusp_weil_20261202/README.md) | CompleteWeil 原实际 cusp 应用已验收；不能自动导出 Kuznetsov 或 Pascadi 异常谱平均。 |
| B-EXT-R05 | prime/Möbius Siegel–Walfisz and auxiliary SW | [已有验收记录](evidence/f043_all16_computed_w_medium_family_20261203/README.md) | 原辅助 k 的互素删除、实际 rough alpha、区间及固定常数；不将 UniformAuxiliarySW 任意 atom 的成立设成外部免费假设。 |
| B-EXT-R06 | Shiu progression estimate / original smooth-tail and shifted-divisor applications | [已有验收记录](ACTUAL_SMOOTH_TAIL_LOG_SAVING_PROOF_AUDIT_20261202.md) | 仅复用已验收的原实际应用；不声称完整 Shiu 定理已形式化，也不重造 Shiu 通用证明。 |

已有供应者的精确声明名在 JSON 中。沿用 pinned Mathlib/goldbach 版本和已恢复缓存。Kedlaya 18.2、Tao Exercise 64 对应原系数附录；Heath–Brown 三阶恒等式、Brun、真实 divisor/character identities 是已有稿内实际推导，继续复用，不变成新的外部输入。F049 已有原严格质量证明，不重做 PNT/Mertens。

## 3. 其余原稿直接引用的边界

- B-EXT-L01：Maynard I Lemma 13.2（analytic-appendix:433），原 rough cross-coprime partition。登记文献与原适用目标；本次尚未绑定到精确实际 Lean 供应者，不自动增设假设，不形式化整篇 Maynard。若必要，优先寻找已有对应实现，再核对实际前提。
- B-EXT-L02：Young Proposition 8.2（analytic-appendix:982），连续 Eisenstein 行与归一化。保留现有 Young 有限/原生 cusp 证明；完整真实谱族的同一性仍在 F041 应用门内，不单设自由谱参数假设。
- 其他参考文献（如 A/C 的筛法输入、数值补充）不因出现在参考文献表中自动成为 B 线新任务。需要时先定位具体冻结稿公式和真实消费者。

## 4. 稿内义务不可外置

- F038 actual geometry, q1 q2 q3 admissibility and bounds
- F039 actual family auxiliary SW instantiation
- F040 actual signed discrepancy identities and coefficient carrier
- F041 same-spectrum applicability, uniform budgets and physical E1/E2 return
- F042 actual HB group and scale construction
- F043 actual signed PP, non-Brun residual, exact low/high split, same Q/rho/W
- F044 actual coprime correction and binding
- F045/F050/F051 actual density/weight/geometry/terminal integration
- F046–F049 actual Bad geometry and endpoint/measure obligations (reuse F049)

尤其禁止把 `RestrictedMediumTarget`、`UniformPrimeProductTarget`、实际 Full87 非 Brun `modeRemainder` 上界、`hdensity` 或 `hUpper` 直接声明为新的稿外经典定理。原小导子有限供应者已被本轮真实应用复用：统一 modeLowRemainder、精确大小导子分解和含完整 log¹⁴ 支付的实际消费者已通过编译、目标 kernel 与声明 type/value 闭包审计（[验收记录](evidence/f043_low_high_conductor_20261207/README.md)）。同一高导子余项在完整物理模数 `q ≤ floor(N^(191/384))` 的贡献已在[本轮实际应用](evidence/f043_high_conductor_subhalf_20261207/README.md)中支付；更大物理模数的统一高导子剩余仍 OPEN，原 ClassicalInputs 的稿内适用性不由此自动解除。

## 5. 后续每轮执行规则

1. 先读本登记、JSON 和原公式锁，定位真实消费者。若属于已登记外部本体，停止重复证明，只传递既有显式参数或复用已验收供应者。
2. 对实际调用，核对原引用的定理版本和范围、假设/量词、对象同一性、常数与预算、归一化；证明**原稿自身的应用条件**。缺少适用性证明记为 SOURCE_INSTANTIATION / OPEN，而不是外部本体待重做。
3. 外部已知但未登记的输入先记录原稿引用、精确消费类型和为何必要；不能擅自新增数学假设。若只是正文自己应该证明的结果，则继续证明。
4. 新证明仅推进稿内最小必要依赖；保留实际 Lean 编译、独立 kernel、真实 type/value DAG 和源绑定的各自状态。报告区分“登记类型”“外部文献输入”“已证供应者”“稿内适用性”“相对输入闭合”“全 Lean 无额外前提闭合”。
5. 若本体外部定理以后已有兼容且完全审计的 Lean 证明，可选择直接替换相应输入，无需重复证明或升级全工程；这不是当前默认任务。

F041 已验收的根是相对显式经典谱输入的推导；`#print axioms` 基础公理报告不解除结构参数。F041/F043/F045/F050/F051/hUpper 仍 OPEN。原登记本身不新增证明，不是外部文献独立复审或最终生产验收；同日后续应用验收已由上述独立记录链接，未更改经典输入合同或看板闭合数。当前锁表直接引用和现有依赖是初始清单范围；未逐个穷尽所有传递外部引用。参考登记项不能直接作为已验收可调用供应者。

原详细记录：[经典输入登记](evidence/f041_classical_input_registry_20261203/README.md)、[F041 消费者](evidence/f041_classical_medium_20261203/README.md)、[F041 修复后的真实 DAG](evidence/f086_retained_moving_actual_mesh_20261206/recovery/slava-f041-runtime-cross-repair-20261207/README.md)。


