# F041：实际非对角谱供应者的两项有界复用尝试

日期：2026-12-09（Asia/Shanghai）。分支：
codex/line-b-m001-actual-s1-20261201。
基线：fb3d2dd5814c01de2dafbf3f63514830ce0c8639。
活动目标：S1 b=3/4；共享原 F041/F043 → hUpper。

**本轮未解除 F041 的真实谱前提，原 F 公式新闭合 0，S1 根新闭合 0。**
完成的是两项直达非对角估计的有界复用尝试，并得到可复现的具体阻塞证据。
没有新增对角引理、条件包装、外部谱理论工程或生产 Lean 声明。

本轮与前一轮的方向说明不同：此次实际查询了当前验收环境的对象，
并从原 native probe 定义推导出一个候选整段下界不成立的数学原因。

## 1. 精确消费者与不变边界

继续使用原声明：

- F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs；
- f041ActualFullCusp_packet_estimate_of_native_classical_losses；
- 原 ClassicalInputs 八字段及同一个 M/H/E/连续谱族。

原 consumer 的 Git blob 为 3176576378d6e4c145794a96984889b78229c589；
原 sourceTrace 定义 blob 为 fcd1b015e6ca2bfed6361dead6adca27e8a36ced。
SOURCE_BINDINGS.json 记录固定版本。原八字段、B_EXTERNAL_INPUTS.json、
F001–F108 冻结式、S1/S2 目标与所有既有验收记录保持不变。

原输入的源层应用核对已在 f041_sieve_applications_20261208、
f041_trace_gap_applications_20261208 等记录中完成。
本轮没有再次把这些旧推导当新成果，也没有重新证明已经存在的条件谱多项式。

## 2. 尝试一：复用 canonical 特征基直接支付真实跨 cusp trace

候选路径是原 canonical basis_packet_inner → B15 负 mark 几何 packet trace。
它若已有已验收实际供应者，确实可去掉自由 basis/hBasis/hFourier 前提；
不能用任意 HilbertBasis 的存在替代 Laplace 特征基及其光滑代表。

只读检查 Slava's Compile Env 的当前已验收 regular-packet 环境：
从原 lean-path.txt 读取全部 **28 个搜索目录**，逐一检查精确模块对象。
以下 canonical 链的对象均未在所查路径找到：

- Part3ActualFullCuspEigenbasis；
- Part3ActualFullCuspResolvent；
- Part3ActualCuspEigenbasisNativeLabels；
- Part3ActualCuspSmoothEigenprofileFamily；
- Part3ActualCuspSmoothFiniteKernelDescent；
- Part3ActualEigenOriginalFourierClassicalModes；
- Part3ActualCuspBasisWhittakerCoefficients；
- Part3OriginalCuspidalPoincareTrace。

作为环境阳性对照，原 F041 条件 consumer 对象存在，
SHA-256 为 da047ccf16dd9e22ee03547b94886417b586e2186e760cba720e8081c9cf1770，
大小 1,551,160 bytes；多条搜索路径命中的是相同哈希。
精确路径、命令任务号和否定范围见 SPECTRAL_CACHE_CHECK.json。

这证明的是**当前指定环境不能直接复用这条 canonical 链**，
不是宣称全世界、整个仓库历史或所有缓存都没有它。
现存 Maass Fourier 验收已支付从给定 smooth/PDE 数据到全高度 Fourier 行的步骤，
但实际 basis、与 quotient 代表的身份及两 cusp 的 eigen-PDE 仍为其前提。
本轮不复证该 Fourier 步骤。

只有取得同一 actual 谱族的已验收供应者及源码/对象绑定后，
这个实例化才重新准入。即使负 mark B15 接通，仍不能自动代表全符号、
任意 m/n 的完整 sourceTrace。

## 3. 尝试二：让现存 Gaussian 几何非对角界直接支付 S05

原 Gaussian 模数和及 energy_bound 的源码可查且保留。
其两个对象也未出现在此次检查的 28 个环境路径中；
没有据此把它们在其他历史环境的潜在状态改成 FAIL。

更实质的发现是，原 seed 与 native radial/probe 定义给出：
这里取原 δ=0 的未截断物理探针；有限窗口或改变正则化的候选不在此次否定范围。

\[
P_r(t)=\pi\,2^{ir}
\frac{\Gamma(\frac12-ir+it)\Gamma(\frac12-ir-it)}{\Gamma(1-ir)},
\]

\[
W_K(t):=\cosh(\pi t)\int_{\mathbb R}
r^2e^{-(r/K)^2}|P_r(t)|^2dr
\le \pi^3t\coth(\pi t),\qquad W_K(0)\le\pi^2.
\]

所以不可能用同一个正 c，在整个 \(|t|\le K\) 上得到 \(W_K(t)\ge cK\)。
这排除了“整体除以 K，就得到累计谱 cutoff 界”的这一逐点下界捷径。
它不是 F041 或 S05 的反例；不否定谱壳 \(|t|\asymp K\) 的正确方案，
也没有把 W_K 与 limitEnergy 的谱展开身份偷当作已证。

完整推导及归一化在 [GAUSSIAN_PROBE_OBSTRUCTION.md](GAUSSIAN_PROBE_OBSTRUCTION.md)。
5 组实际 Bessel 积分及 4 组无权积分的数值交叉核查通过，
最大前者绝对差约 2.336e-19；[probe-check.json](probe-check.json)
明确标记为 sanity check，不是数值证书或 Lean 验收。

正确的 Gaussian 重建仍要完成实际谱身份、低段/谱壳、极限交换、
原两 cusp 和符号、全纯分量。按原 B_EXTERNAL_INPUTS.json 的边界，
这已经进入原引述的 Drappeau/Pascadi 大筛证明本体；
本轮不启动该扩展，也不添加假设包装充当供应者。

## 4. 复用优先与成本结论

| 方案 | 已有工作 | 尚未支付的部分 | 本轮决定 |
| --- | --- | --- | --- |
| 原 F041 条件返回链 | 已有验收及原对象 | 同族真实 classical inputs | 直接保留复用，不重复编译 |
| canonical 负 mark trace 实例化 | 旧源码候选、已验收条件 B15/Fourier | 实际 eigenbasis/smooth/PDE 链及其源码对象凭证 | 当前环境无可用供应者；不新造同名链 |
| Gaussian 直接累计 cutoff | 几何源界 | 真实谱身份；所需统一 cK floor 还不成立 | 排除这个具体捷径 |
| 正确 Gaussian 谱壳重建 | 可行的几何尺度 | 低段、谱壳、完整谱分解、两 cusp/符号/H | 属外部证明本体；本轮不开展 |

本轮没有做 S1 弱化、常数接口迁移、整库重编译或数值大表工作；
上述外部证明工程的时间成本未知，不编造估计。

## 5. Terminal delta

| 项目 | 本轮结果 |
| --- | --- |
| 活动 root | S1 b=3/4；原 F041/F043 → hUpper |
| 实际目标 | 原 signed packet 的同一实际谱族非对角估计 |
| 前提集（前） | 原八字段仍须实际供给；重点 sourceTrace 最后几何等式、regularSieve、exceptionalFixed、exceptionalAverage |
| 旧供应者复用 | 原条件 packet/F041 consumer；既有 trace 收敛、Fourier、区间补全证据 |
| 新验证的必要证明祖先 | 0 |
| 新增必要有限证书覆盖 | 0 |
| 已解决的诊断问题 | canonical 链不能在所查环境直接复用；原 Gaussian 整段 cK floor 捷径不成立 |
| 前提集（后） | 与前相同；未隐藏或删除任何 classical input |
| 新 Lean / strict build / kernel replay | 0 / 0 / 0 |
| 新原 F / F041 / F043 / S1 root 闭合 | 0 / 0 / 0 / 0 |
| 下一不可替代动作 | 取得并绑定同一实际谱族的原 trace / S05–S07 已登记供应者；来源相同、类型适用且有凭证后才可实例化 |
| 暂停边界 | 重新构造特征基、Plancherel 或大筛证明本体不属于本轮；不得以对角辅助或条件包装代付 |

这里只排除了两项具体候选；不是断言所有稿内路线都已穷尽。
原困难数学仍为 OPEN。依据 goldbach-fast-formalization 的 terminal-first、
不扩展外部证明本体和禁止假进展规则，本轮在该边界记录阻塞。
没有更改原八字段或新增公理，也没有干预其他主线和运行中的任务。
