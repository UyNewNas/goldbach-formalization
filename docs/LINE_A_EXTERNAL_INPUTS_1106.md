# 主线 A 外部数学输入登记（1106 冻结稿，2026-12-07）

**执行入口：** `import ImbalancedChen.LineAExternalInputs`，或为降低编译加载成本只 import 对应较小的上游模块。该入口只集中已有 24 个直接外部 imports，没有新增数学声明、证明或公理。此表不是待证明任务清单。

适用 F011–F037、F103，第一阶段 b=3/4。原稿、原始数值目标和第二阶段保持不变。后续先查询本登记及已有项目供应者，直接使用确切类型的上游定理；不重新证明其证明体系。已验收本地适配亦直接复用。新增必要外部输入需先登记准确来源、完整类型、适用条件、实际消费者和证明证据。若数学上已有外部定理但未找到可用 Lean 证明，只登记精确陈述及显式参数，不用新 axiom，不把有未闭合前提的结果称为无条件证明。

## 输入族和必须保留的稿内边界

| ID | 外部输入／现有供给 | 稿内义务和适用条件 |
|---|---|---|
| A-EXT-01 | PNT：AnalyticNumberTheory.PrimeDistribution.primeCounting_asymptotic_real | 实端点 floor、严格区间和实际统一误差；不得假设实际密度 |
| A-EXT-02 | 素数倒数和 log-scale 极限：tendsto_primeReciprocalLogInterval；加权 Mertens：tendsto_weightedPrimeReciprocalLogSum | 0<a<b，测试函数在 Icc a b 连续；实际剔除目标素数、排序、distinct、有限秩积分对应 |
| A-EXT-03 | Mertens 乘积公式 mertens_product_formula、primeProduct_asymptotic_order | x≥2；严格 p<z 与 ceil(z)-1 对齐；F025 真实目标 Euler 比、尾积、2e^{-gamma} 和 4 归一化 |
| A-EXT-04 | 普通 Rosser 权重 lowerWeight/upperWeight、boundedOne、active、divisor_sum | squarefree、n∣M、下筛 p<L、上筛 1<L；原稿因果树、首退出、实际支持及 n=0/负整数适配保留 |
| A-EXT-05 | 维数一基本引理 exists_smallWeight_source_density_sandwich；exists_progressionOmega_dimensionOneProductBound | ω multiplicative、0≤ω(p)/p<1、维数一 product bound、0<ε<1/8；实际 w=D^{ε²}, L=D^ε；两项误差独立支付 |
| A-EXT-06 | Suzuki Proposition 11.8 正退出级数与 Lemma 14.7 单侧 Rosser 密度；已有 SuzukiUpperRosserAllDepth、SuzukiLemma147JurkatRichertInterval、SuzukiChenAdaptiveDepthAbsorption、SuzukiDensityBoundingSieveBridge、upperRosserSuzukiExactBridge | 上筛 s>1、下筛 s≥2；合法 carrier/cap/level、维数和误差；F024 的实际剔除 p∣N、有限秩夹逼、紧参数一致性不直接假设 |
| A-EXT-07 | Jurkat–Richert §13 hat-source：jr1965Section13HatSourceContract；Suzuki summable 系列、suzukiLayer_one_antitoneOn_parityDomain、suzukiLayer_one_continuousOn_parityDomain、suzukiProposition118SourceQ_nonneg_and_le_hat | 已有 source contract 直接用，核对 β>1 和各层 parity domain；不重证外部层级体系 |
| A-EXT-08 | 线性筛 F,f 初始区间、延迟方程、归一化：suzukiLowerSieveFactorFirstInterval_eq_log、suzukiProposition118SourceTMinus/Plus_weighted_sub、hasDerivAt_weighted_suzukiProposition118SourceQ、suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract | 保留实际 F/(2e^γ), f/(2e^γ)、s≤2 零分支、整数结点；weighted_sub x≥2/3、x≤y；DDE s>2 且 s≠3；原稿 D(s)≤D(10)(10/s)^2 与完整尾积分仍稿内；既有曲率/导数适配直接复用 |
| A-EXT-09 | ordinary sieve 小末素数残差/指数尾：exists_actualT_exp_bound、exists_goldbachB8PlusBoundingSieve_dimensionOneLocalProductBound、lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported、sourceDiscreteEuler_eq_suzukiVProduct_nat | 维数一、2≤K、合法深度、s≥2、s^13≤log R、exp(1)≤log R、ceil cutoff≥2；实际截断与完整尾部积分 |
| A-EXT-10 | 既有边界质量与普通分析工具：BoundaryIntegrals、BoundaryMass、RosserChains、SuzukiUpperRosserBoundarySourceSuccLayer、Mathlib | 直接用 Fubini、换元、凸凹、测度零、积分界；稿内几何对应、域覆盖及数值证书必须保留 |

原稿 pin：UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa。argument.tex 204–343；sieve-appendix.tex 221–351（明确引用 Suzuki Proposition 11.8、Lemma 14.7 与 Mertens）；numerical-appendix.tex 122–165、198–300。版本与实际源声明详见 JSON。上游 goldbach-lean@09b97db5764ade1246bfb77206baa1b124760958，Mathlib@e4c91783ca8e6a7c693ae624ade32fd22d4e43c1，Lean v4.33.0-rc1。

**不可外移：** F011–F028 原稿真实 g_N、C_N、因果树、许可、首退出、实际 uniform density 及增益；F029/F030 真实六/八层几何与同父节省；F031–F037/F103 原稿基础成本、实际节省、完整尾部、两项误差、严格比较及真实同系数密度。PP 是本稿主线 B 供应者，不是外部已知定理。数值网格和积分证书不能借外部输入名义跳过。旧 F031 机械前缀续跑 HOLD，参考 F031CostAudit20261207。

## 实际可调用清单及验收

- [Lean 导入入口](../ImbalancedChen/LineAExternalInputs.lean)：严格编译 29.93s、独立 leanchecker 9.86s，均 EXIT=0；复用上游已有对象，不重编外部证明。
- [源级入口登记](../verification/p1a-line-a-20261130/evidence/LineAExternalInputs20261207/SOURCE_IMPORTS.json)：15 个根、364 个可达项目模块名、24 个外部直接 import。两处本地缺失源文件在固定远端核对了 import 及后续链；本地 worktree Git 元数据不可访问，不能称整个本地源码与远端完全一致。
- [实际声明边界](../verification/p1a-line-a-20261130/evidence/LineAExternalInputs20261207/COMPILED_EXTERNAL_BOUNDARY.json)：10 个有缓存的根模块、406 个根声明、1,945 个项目声明、127 个直接外部常量（66 theorem、53 definition、8 other）；完整类型、实际类型和证明值依赖边、传递公理报告。127 项均无非标准公理。
- [核心外部定理的源声明和固定版本位置](../verification/p1a-line-a-20261130/evidence/LineAExternalInputs20261207/KEY_INPUTS_SOURCE.json)：34 项全部找到，20 项与本轮上述声明审计吻合；14 项为 pinned source present，补充公理/类型检查超时，不能标为本轮内核验收。首次新增调用时只核对实际类型和传递假设。源 excerpt 以链接原声明完整类型为准。
- [声明审计程序](../verification/p1a-line-a-20261130/evidence/LineAExternalInputs20261207/AuditLineAExternalInputs.lean)、[实际编译验收记录](../verification/p1a-line-a-20261130/evidence/LineAExternalInputs20261207/RECEIPT.json)。

调用示例（不复制证明）：

```lean
import ImbalancedChen.LineAExternalInputs

#check AnalyticNumberTheory.PrimeDistribution.primeCounting_asymptotic_real
#check MathlibNt.SieveTheory.MertensTheorem.mertens_product_formula
#check MathlibNt.SieveTheory.MertensTheorem.tendsto_weightedPrimeReciprocalLogSum
#check MathlibNt.SieveTheory.suzukiProposition118SourceTMinus_weighted_sub
```

五个审计根没有当前可用编译对象，F037-S1 根仍 OPEN。最终完整外部声明穷尽性要等真实根 DAG 闭合再核验；不把本轮 source scan 当作终端证明。此轮没有新增外部定理证明、数学假设或新闭合 F 公式；G19 和 B/C 未修改。本地入口对象保留，远端提交文本而非未授权二进制上传。
