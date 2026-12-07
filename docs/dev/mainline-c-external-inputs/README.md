# 主线 C：1106 冻结稿外部输入边界（2026-12-07）

## 强制执行规则 / STOP-AT-EXTERNAL-INPUT

本清单适用于 F052–F102 及 C 消费的 F038–F051 共享接口，保留 S1 (b=3/4) 与 S2 (b=0.74816865) 各自的预算和目标。后续每次 C 任务先查本清单和真实消费者类型；已有定理直接 import / exact / apply，不重新形式化其证明。外部已知结果如果没有兼容 Lean 证明，按原文的完整陈述登记为显式命题参数，保留全部适用条件、量词、常数、对象身份与来源；禁止添加全局公理、占位证明或把未核验输入当成已证明定理。没有 olean 是工程阻塞，不是外部数学待证义务。优先恢复现有供应者、必要时仅编译原有源码，不重写其数学证明。

本稿原创定理即使由 A/B 或 P1/P2 提供也不成为外部输入。C 可以消费精确的共享证明参数，但工程总根仍须兑现这些参数。禁止把原稿需要证明的积分界、实际密度、PP、hUpper、hLower、h1011 或最终定理改写成已知外部定理；禁止使用尚未兑现的参数作为无条件闭合证据。

## 固定版本

- 论文：[1106 frozen manuscript](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex)，commit `b09e5791235ea2249ebc100db9d728251b276efa`。
- F 映射：`short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的 `docs/FORMULA_SUPPLIER_MAP.tsv`。
- C 审计起点：`06dec7c2d10262fe6ef7e7229717a80986b85732`。
- goldbach 依赖：`subfish-zhou/goldbach-lean@09b97db5764ade1246bfb77206baa1b124760958`；Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；Lean 4.33.0-rc1 `62eed1db4d67327ec8120be05f1a1b0847d74561`。
- 统一入口：`import ImbalancedChen.MainlineCExternalInputs`，使用命名空间 `ImbalancedChen.MainlineC.ExternalInputs`（外部定理）和 `ImbalancedChen.MainlineC.Reuse`（本仓库现有适配定理）。
- 验收口径：CORE = 隔离缓存环境中的导出入口已严格编译，所列定理通过公理审计；SOURCE = 已核对源码或原稿引用，尚不可宣称本环境 Lean 证明已验收；SHARED = 本稿内部跨线义务，非外部事实。完整历史证明项 DAG 未重放，不以本清单宣称生产根闭合。

## 一、C 的直接外部数学输入

| ID | 外部结果 / 适用边界 | 复用入口与状态 | C 消费范围 |
|---|---|---|---|
| C-E01 | PNT，真实 primeCounting，实数自变量取自然数 floor；误差趋于零。 | [PrimeNumberTheorem.lean](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/AnalyticNumberTheory/PrimeDistribution/PrimeNumberTheorem.lean) `AnalyticNumberTheory.PrimeDistribution.primeCounting_asymptotic_real`；CORE。 | F052–F102 的素数端点与切换质量；`UniformPrimeTail` 是本稿适配。 |
| C-E02 | Mertens 第二定理与素数乘积渐近。x≥2，误差分别为 O(1/log x)、O(1/log² x)。 | [MertensTheorem.lean](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/MathlibNt/SieveTheory/Arithmetic/MertensTheorem.lean) `mertens_second_theorem`、`mertens_product_formula`；CORE。 | F052–F102 的筛密度归一化。[sieve appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex) 的 Euler 因子、目标素因子排除、常数 2 与 4 仍须保留本稿推导。 |
| C-E03 | 素数倒数和：0<a<b，区间 N^a 至 N^b 的倒数质量趋于 log(b/a)。 | [PrimeReciprocalLogScale.lean](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/MathlibNt/SieveTheory/Arithmetic/PrimeReciprocalLogScale.lean) `tendsto_primeReciprocalLogInterval`；CORE。实际半开区间、1/(p−1) 和排除条件用 `Reuse.tendsto_actualPrimeReciprocalMass`。 | F052–F102 的积分测度。多变量区域、边界支付和实际权重不是外部定理。 |
| C-E04 | Buchstab 函数：1≤u≤2 时 ω(u)=1/u；2≤u≤3 时 ω(u)=(1+log(u−1))/u；u≥2 时 uω(u)=1+∫₂ᵘω(t−1)dt；u≥1 时 1/2≤ω(u)≤1。 | `LiLiuPrereqBuchstab.{buchstab_eq_one_div,buchstab_eq_log_div,mul_buchstab_eq_integral,buchstab_bounds}`，CORE；额外导出 buchstab、buchstab_le_one、one_half_le_buchstab。 | F076–F086、F094 等。稿内特制的 cω=70893/125000 界、强化域与数值证书仍是本稿义务。 |
| C-E05 | Buchstab 粗数渐近。对于固定 u₀>1, ε>0，存在 X>1，使得 x≥X、u∈[u₀,100] 时 uω(u)x/log x>0 且 roughCount(x,x^(1/u)) 除以该主项的相对误差 < ε。 | [LiLiuPrereqBuchstabUniform.lean](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/MathlibNt/SieveTheory/LiLiuPrereqBuchstabUniform.lean) `roughCount_uniform_buchstab`，SOURCE，当前缓存缺失。已写好 source-only 导出入口。 | F076–F086、F094；`P5U6ManuscriptSwitchedMass` 使用 u₀=3/2。不得自动扩张到 u>100 或 u→1；单位商与靠近 1 的域另按稿内 PNT 分支处理。 |
| C-E06 | Rosser 上下筛权：单位有界、实际支撑、逐点筛不等式，保留平方自由、严格筛水平和除数集合。 | [LiLiuPrereqWFSmallRosser.lean](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/MathlibNt/SieveTheory/LiLiuPrereqWFSmallRosser.lean)，`lowerWeight/upperWeight` 及 boundedOne、active、divisor_sum_*；CORE。实际对象用 `Reuse.actualSmallRosser_sandwich_nat`、`actualSmallRosserMinus_abs_le_one`、`actualSmallRosserPlus_abs_le_one`。 | F052–F075、F076–F086。实际目标的除素数、符号、零边界、选定策略树均在稿内。 |
| C-E07 | 小 Rosser 筛基本引理，乘法密度及维数一乘积条件，固定 ε 后取充分大筛水平，保留原小筛上下密度误差。 | [LiLiuPrereqWFFundamentalLemma.lean](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/MathlibNt/SieveTheory/LiLiuPrereqWFFundamentalLemma.lean) `exists_smallWeight_source_density_sandwich`；CORE。`Reuse.exists_actualSmallRosser_density_sandwich` 是实际 w=D^(ε²)、L=D^ε 的适配。 | F075–F086 的 presieve/β 输入。共同 β 选择、正负号和实际物理水平不外包。 |
| C-E08 | 普通线性筛 F(s)、f(s) 的精确密度近似（Suzuki Prop.11.8, Lemma 14.7；Jurkat–Richert）。原始供给定理的 s 范围、层深与 source contract 不得省略。 | [upper](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/MathlibNt/SieveTheory/LinearSieve/Suzuki/SuzukiUpperRosserAllDepth.lean) `upperRosserDensity_at_natCeil_of_allDepth`；[lower](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/MathlibNt/SieveTheory/LinearSieve/Suzuki/SuzukiLemma147JurkatRichertInterval.lean) `exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source`；CORE。前者原始范围 3/2≤s，不可直接声称覆盖 s>1。采用已证实际 quotient compact normalized 上下阈值，上筛比值 >1、下筛 ≥2，以实际声明为准。 | F052–F086，尤其 `sv:literal-density`、普通基线、转换至实际物理密度。 |
| C-E09 | 经典 Bombieri–Vinogradov，平方根以下带对数损失的范围；不能当作超平方根 PP 或 Restricted Medium。 | `AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.standardBombieriVinogradov`，[source](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/MathlibNt/AnalyticNumberTheory/BombieriVinogradov/Bombieri1965Richert418Unconditional.lean)；CORE。实际签名、区间和加权误差复用 `Reuse.part3_sum_abs_primeAPError_log_saving`、`part3_abs_sum_mul_primeAPError_log_saving`、`part3_abs_sum_mul_primeAPIntervalError_log_saving`。 | F076–F086 中经典区间误差，完整水平须符合原定理。 |
| C-E10 | 经典 Buchstab 分解与 Wu 原有组合筛不等式。仅接受与原有有限计数对象精确对应的陈述，不能把本稿新双筛递推整体替代成 Wu 定理。 | [FiniteWeights](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/research/wu2008/src/MathlibNt/Wu2008DoubleSieve/FiniteWeights.lean) `Wu2008DoubleSieve.finite_three_prime_upper_weight`；[Buchstab](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/research/wu2008/src/MathlibNt/Wu2008DoubleSieve/Buchstab.lean) `finite_buchstab`、goldbach_buchstab 系列；SOURCE，research 子树。另有本仓库 `P5PositiveQuotientBuchstab.{marked_buchstab_identity,marked_child_mass_nonneg,marked_child_fibre_common_level}`，当前 olean 缺失。 | F076–F082；本稿 one-step、21 项点态证明、固定总 Q、70+36 动作、seed、反馈及积分归一化仍须证。 |
| C-E11 | Wu 既有粗数统一接口与卷积 BV；只能在原有实际非单位对象及完整筛水平条件下消费。 | [NonunitRoughUniformCore](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/research/wu2008/src/MathlibNt/Wu2008DoubleSieve/NonunitRoughUniformCore.lean)、[ConvolutionBV](https://github.com/subfish-zhou/goldbach-lean/blob/09b97db5764ade1246bfb77206baa1b124760958/research/wu2008/src/MathlibNt/Wu2008DoubleSieve/ConvolutionBV.lean) `convolution_bombieri_vinogradov`；SOURCE，research 子树，不是根 Lake 库。当前已证 C 经典区间调用优先使用 C-E09 的实际适配。 | F076–F086 的候选复用，具体是否消费由精确类型决定。 |

Mathlib 的基础算术、唯一分解、积分、求和、极限和代数恒等式一律复用，不另设研究任务。上表覆盖按冻结稿与当前已定位 C 消费路径得到的直接输入类别，不以引用文献的整篇论文作为输入。

## 二、通过 B 间接依赖的稿外输入（C 不重证）

这是 C 的传递来源清单，**不是已经验收的 Lean 供应者列表**。确切 B 端引用范围以 [coefficient-appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex) 与 [analytic-appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex) 为准。缺少 Lean 定理时由 B 在其边界以精确命题参数声明；C 不新增谱理论、L 函数或大筛证明任务。

| ID | 稿外结论 / 关键条件 | 来源 |
|---|---|---|
| C-BE01 | 素数与 Möbius 的经典 Siegel–Walfisz：小模数、对数幂一致误差。附加 coprimality、Mellin 扭曲与全模数归约由本稿证明。 | coefficient-appendix 的 rough-SW（585–610 行）；Tao 练习 64 与经典 μ-SW。 |
| C-BE02 | 原始乘法特征大筛，区间长度 H、导子≤R，右端 (H−1+R²)∑|z(n)|²。 | Kedlaya Thm 18.2；coefficient-appendix 414–478。 |
| C-BE03 | 完整 Kloosterman 和 Weil 界 τ(q)√q√gcd(q,a,d)，以及经典 BV、字符正交、Poisson/Fourier 基础。 | analytic-appendix；现有候选 `MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.completeKloosterman_weil` 及 `Part3CompletedReciprocalWeil`。 |
| C-BE04 | Shiu 的短区间乘法函数平均界；Maynard I Lemma 13.2 的原有分割引理，仅按各自原始条件。 | analytic-appendix 前置估计、分割处。 |
| C-BE05 | Drappeau Lemma 4.3 的 cusp 转换：trivial character、(a,z)=1、指定 scaling matrices，保留 e(ay/z) 与载体 e(−ay/z)。 | analytic-appendix 942–1067。 |
| C-BE06 | ABL Lemmas 3.1–3.2 与 (3.3)：coprime packet 与 dilation 归一化、ν|a^∞、(n,a)=1，R=√abs(n)ρ；不把不同 dilation 的特征值当作相同。 | 同上。 |
| C-BE07 | Kim–Sarnak：7/64 指数（异常谱 τ≤7/32）；packet 成本 (abs(a)ν)^(7/64+ε)。 | 同上。 |
| C-BE08 | Kuznetsov 谱分解、Pascadi Prop E / Young Prop 8.2 Eisenstein 归一化、Drappeau Prop 4.7 与 Pascadi Lemma H 的常规谱大筛；Pascadi Lemma D 的测试函数估计。保留 Maass/holomorphic/continuous 测度及 T≥1、L≥1/2 的条件。 | 同上。 |
| C-BE09 | Pascadi Thm A：固定层异常谱大筛，X≪max(1,z/L)；系数与高度独立。Thm J：层平均异常谱大筛，X≪max(V,Z²/V)，共同区间 I⊂(V,2V] 与共同 phase。较大 X 的推演及截断部分由稿内证明。 | 同上。 |

Maynard II Thm 1.1、Lichtman Thm 1.7、Li–Liu 既有指数结果、Runbo Li 已有 Chen 系数是背景或比较，不得直接作为本稿新阈值的供应者。外部输入以原稿实际调用为准，不能用后来的较强定理偷偷替代 1106 证明。上述谱叶只作传递边界登记；未完成精确 Lean proof-term/DAG 核验，不声称可直接 import。

## 三、严格禁止外部化的 B→C / A→C 共享输入

- F038–F043：`ImbalancedChen.Part3.{UniformPrimeProductTarget,RestrictedMediumObligation,UniformAuxiliarySW}`。定义位于 `Part3DistributionTargets.lean`，不是已证明定理。C 在同一个真实 Q、rho、W 及完整水平上接收 B 的证明；C 不重证 B 的数学。F043 的 HB 三阶拆分、签名 PP、截断、SW 适用条件等均属于稿内。
- F044–F051：实际物理密度及 positive product consequence。必须绑定相同真实 sieve policy、K、非负权重和族。已有 `p5z_eventually_positive_family_upper_of_same_rho`、`p5z_eventually_markedFamily_upper_of_actual_rho_with_density` 等按原签名复用，不把未兑现的 density / PP 前提当成外部事实。
- F052–F102：十一项原始上下界、真实点态 Chen 权重、配对与重分组、数值证书、有限种子、积分域、两类损失、U10+U11、最终 hLower，均为稿内；原 1106 附件是本稿证书，不是稿外证明。

## 四、已完成与尚未验收

核心入口在既有隔离对象环境中严格编译成功，leanchecker 成功；18 个外部定理与 11 个本仓库适配定理的逐项公理输出见 audit.log。仅 propext, Classical.choice, Quot.sound。入口只 export 现有常量，不新增证明或假设。源 blob `9704f1f15b5480b4bd9c8ec07192da6d84d9030a`。这不等同于全新生产环境重建全部依赖，所有传递缓存的来源身份尚未独立逐个重放。

源码存在但未验收入口位于 `docs/source-only/20261207-mainline-c-external-inputs/src/ImbalancedChen/`：
- MainlineCExternalRoughInputs.lean：C-E05，固定原有 roughCount_uniform_buchstab。
- MainlineCSharedInputs.lean：B→C 的原稿命题接口，明确不提供证明。
- MainlineCResearchReuse.lean：C-E10/E11，research 子树候选；不得在未审计前并入生产根。

缺少 LiLiuPrereqBuchstabUniform、Part3DistributionTargets、PositiveQuotientBuchstabP5 三个直接缓存。已存在的原始定义/证明源码不因此成为重证任务。今后若新增外部输入，先追加来源、原文定理编号、实际消费者、精确陈述、版本及证据状态，再允许调用；不默认批准未列明的更强假设。每次验收报告单列 external/source-only/shared/own 四类，不把入口导出当作任何 F 公式闭合。

## 五、S1/S2 与后续调度

本次仅冻结输入边界，不推进 F086、不调整其他主线、不改稿件，不改变 S1/S2 目标与预算。后续从 C-E01–11 和实际共享接口直接调用；本稿所需的新证明只负责原有推导及适用条件。对未形式化且原稿明确引用的外部定理采用显式定理参数完成相对该输入的稿内闭包；最终无条件 Lean 根的闭合状态仍需核验全部实际证明项。
