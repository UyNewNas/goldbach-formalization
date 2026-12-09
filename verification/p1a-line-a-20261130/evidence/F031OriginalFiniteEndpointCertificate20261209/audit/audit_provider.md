# 主线 A：S1 实际供应者与最短 finite-positive 接口审计

审查日：2026-12-09（北京时间）。状态：`READ_ONLY_SOURCE_REVIEW`。

固定仓库为 `/workspace/scratch/26b31f583672/a-repo`，分支 `codex/p1a-line-a-20261130`，审查 HEAD 为 `1ecde459cc9010d9805af755cd9dac0f14b52e56`。本审计仅读取 Git 源、已有回执和本轮候选源；没有编译、远程执行、排队、重算数值表、修改仓库或发布。本文自身写在指定 scratch 目录。

## 1. 当前选择与结论

**本轮最短的实际必要推进是：新 U0 上界 + 原普通 root 的精确积分身份 + 已有完整域一致逼近，得到实际 finite third functional 的原四槽预算及同一 density reserve 的四分之一。** 这确实构造缓冲阈值和网格阈值；不是再对自由常数包装一个标量不等式。

候选 `P4AOriginalCertificateFiniteEndpoint.lean` 的源码审查通过。它保留当前 compact 证书的四个前提，使用同一组 `e0/m0` 同时给出原 compact/tail 接口和实际普通 root 加 finite third functional 的上界。没有新增分析、可积性或收敛前提；没有再支付完整 tail，也没有使用系数 reserve。

初期探索的实际 old3 cofinal 接口有真实分析内容，但其缺失对象恢复成本超过本轮可接受的必要范围。根线程已停止该路线。`audit_source.md` 前部的 old3 建议是这一决策前的历史审查；当前执行选择以 `SELECTED_FINITE_ROUTE.json`、`FINITE_ROUTE_DEPENDENCY_DIFFERENCE.json` 和本文为准。其余 old3 草稿保持 `SOURCE_ONLY`，不计本轮验收。

本审计未读取本轮编译回执，故下列新候选结论均只报 **源码审查 PASS**。实际 strict/kernel/DAG 状态必须以根线程产生的本轮回执另行登记。

## 2. 新 finite-positive 接口确实消费什么

已验收的入口是：

```lean
ImbalancedChen.P4AOriginalCertificateBaseCost
  .original_four_costs_le_baseUpper_sum
```

其数学内容为原四成本

```lean
4 / thirdPrefixTheta +
  P2FirstIntegralSeriesSourceOnly.originalFirstIntegral +
  actualExtendedThirdIdealFunctional ≤
    ((∑ i, P2OriginalCertificateBudget.baseUpper i : ℚ) : ℝ)
```

完整第三项中已经包含 compact 和 small-last tail；核系数 4、原域、`Theta = 299/500`、`rho = 19/96` 均沿用现有定义。现有 source 是：

`verification/p1a-line-a-20261130/evidence/F031OriginalFourCostCertificate20261209/lean/ImbalancedChen/P4AOriginalCertificateBaseCost.lean`

本轮 candidate 首先使用原有真实分析身份：

```lean
P4AOrdinaryRootFirstIntegral20261024zSourceOnly
  .originalOrdinaryRoot_eq_constant_add_originalFirstIntegral
```

即 `originalOrdinaryRoot = 4 / thirdPrefixTheta + originalFirstIntegral`，得到实际 `root + idealThird ≤ 原四槽和`。将两种原四槽表达式相等写成私有 `norm_num` 证明是身份转换，没有新预算。

随后复用已有：

```lean
theorem actualExtendedThirdFiniteFunctional_uniform_approx
    {ε : ℝ} (hε : 0 < ε) :
  ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ 1 / 384 ∧ ∃ m0 : ℕ,
    ∀ e : ℝ, 0 ≤ e → e ≤ e0 → ∀ m : ℕ, m0 ≤ m →
      |actualExtendedThirdFiniteFunctional e m -
        actualExtendedThirdIdealFunctional| ≤ ε
```

该定理源于完整原域上的真实核 L1 差及其一致小量，已提供全域可积性；调用者不承担另一个 selector limit、integrability 或近似假设。候选取 `ε = originalDensityReserve / 4`，先证明

`finiteThird ≤ idealThird + originalDensityReserve / 4`，

再用同一个 `e0/m0` 得到以下两个结论：

1. `finiteThird ≤ originalCompactThirdCorrection + Tnew + originalDensityReserve / 4`，由已有 `idealFunctional_le_compact_add_Tnew` 接出，保留原 joint-schedule 所需的 source 接口。
2. `originalOrdinaryRoot + finiteThird ≤ 原四槽和 + originalDensityReserve / 4`，由新 U0 界接出。

**方向检查：** 不能只从 `finiteThird ≤ compact + Tnew + u/4` 和 `root + idealThird ≤ 四槽` 推出第二项，因为 `idealThird ≤ compact + Tnew` 方向相反。当前 candidate 正确地直接从 `finiteThird ≤ idealThird + u/4` 接新 U0，未犯此问题。

同一 density reserve 为

```text
145007961227048312210593427530128000784681 /
11807308407697609823574244952794825721118720000
```

两个 conjunct 共用一次 `u/4` 误差和同一 witness；不是两个误差相加。完整 tail 只在既有 ideal/compact 拆分中出现一次。另一独立的 coefficient/compiler reserve 在本结论中未使用。

## 3. 四项证书边界完整保留

新 finite-positive 定理以及它的 `root + ideal` 祖先都保留：

```lean
(rows : List Row)
(hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
(hGeometry : ∀ row ∈ rows, GeometryOK row)
(hNumeric : ∀ row ∈ rows, NumericOK row)
(hSum : (rows.map Row.upper).sum = originalRemainderUpper)
```

`hSource` 是完整 canonical Rect 列表的相等；`hSum` 是精确等式，非松弛预算：

`originalRemainderUpper = 144428569432343675334761`（Q80 numerator）。

本轮没有在 Lean 实例化具体 11290 行，没有解除任一上述前提，没有把 Python `True` 升格为 Lean 证明。已接受 prefix 仍为 18，未解除余项仍为 11290；F031、实际 parent6 净成本和 F037-S1 仍开放。

## 4. 最小导入切分与实际恢复差额

选定的源码修改如下。身份以本审计实际读取的字节为准。

| 文件 | 字节 | SHA256 | 本轮角色 |
|---|---:|---|---|
| `candidate_sources/ImbalancedChen/P4AOriginalOrdinaryRootCore.lean` | 515 | `cc9f0f9efaa4e75d8f153673b1086f43a5269afbf9f085bca8202ec197fbb419` | 新定义 core；保留原 namespace、名称、函数体 |
| `candidate_sources/ImbalancedChen/P4AOrdinaryRootFirstIntegral.lean` | 5155 | `442c0878b7e797c57ce4e82d9d05915dbb20ad81aef1badab0f94fe3e690213f` | 旧实际分析；仅更换第一条 import，全部证明体/类型不变 |
| `candidate_sources/ImbalancedChen/P4ACompactBaselineLimit.lean` | 6337 | `22ee36d62af168dfc2b48ad33f9d19e7ef64943d4e18ee64cff25d413fa9c587` | 旧 owner 兼容源码：import core 并删除已迁出的同名 def；不在新消费者导入链 |
| `candidate_sources/ImbalancedChen/P4AOriginalCertificateFiniteEndpoint.lean` | 4524 | `d15a7f11fdaffb3cc2ae77901ec483f582c8d6a69e9379a3def48ac1683bc448` | 新实际 finite-positive 消费者 |
| `candidate_sources/OriginalCertificateFiniteEndpointAudit.lean` | 4031 | `32e49b740cbcf512e66b82b94f35d2834ecfcdbd4f27bfe3c723be7924318048` | 五根实际声明依赖诊断；非数学供应者 |

新 core 仅 import `ActualThirdPrefixTailIntegralCore`。重定向后的普通 root 积分模块只 import 该 core、`P2FirstIntegralSeries`、`ActualThirdOriginalLocalCurvature`。新消费者只直接 import 重定向后的积分模块及已验收的 `P4AOriginalCertificateBaseCost`。

因此，现有四成本对象集合之外，选定数学执行差额是 **两个必要解析模块 + 一个新消费者**；另有一个诊断模块。`P4ACompactBaselineLimit` 是兼容性源码修改，不能在未实际编译时计入新对象或验收阶段。旧 owner 的缓存对象也不能在 source 改动后自动宣称与新 source 对应。

该差额与旧 old3 候选的 >240 缺失对象成本不同；本审计不再扩展旧图。新 source 不直接 import `P4AActualFinitePositiveEndpoint`、`P4AOriginalFourPositiveEndpoints` 或旧 full-forest 数字入口。完整实际声明 DAG 的排除结论仍须由根线程的 compiled audit 证明，不能仅用源级 imports 代替。

### 已验收缓存边界

下列对象已记在前轮的 `F031OriginalFourCostCertificate20261209/IMPORT_IDENTITY.json`；这里复用已有记录，未远程重探或重建。

| module（均为 `ImbalancedChen.` 前缀） | 字节 | 对象 SHA256 |
|---|---:|---|
| `ActualThirdPrefixTailIntegralCore` | 1048832 | `30a53588a63ac1b311d747ce758097838af86f280f177b394d7b997037c51f7c` |
| `ActualThirdOriginalLocalCurvature` | 738008 | `a00d71b836ab3b31a6a48f60c9fd456fc5b036806732cbde400f7d2b843ffd38` |
| `P2FirstIntegralSeries` | 405200 | `72eeececb1c1af297f27d3d20a1a9ba04886508721f2acd998eec64e9051195e` |
| `ActualExtendedThirdFunctionalConvergence` | 113496 | `aee31ab382861980535fcdc17356f0bec211d2fe6b2d5c94d48636f51bb726fb` |
| `Part4ActualThirdFiniteDensityReserve` | 210832 | `4aeb621c453268ea501c6644749e48325b7a17c9bf3a204cf5c2da0fc8a8ced5` |
| `P4AOriginalCertificateBaseCost` | 214080 | `42b3799b27a57423d19d5cf8b72e153734f8fe7ee954aab2d45f14a0744d10e7` |

旧对象记录的 resolved roots 包含 `/workspace/g19-runtime/lib`、`/workspace/f031-primitive-2d-soundness-20261206/lib` 和 `/workspace/f031-original-basecost-20261209.d4sm7i61/lib`。路径名称不是数学范围；本轮仍不扩展 G19 数值链。

## 5. S1 标量接收器的真实义务

`ImbalancedChen/P2StageOneRetainedAscendingBudget.lean` 的 source SHA256 为 `11bc8ae0378131b1810ec43df4f1ce1cf6b1ced7e0092dcf7f76d8a6ee1acc95`。

其 `upperCap_of_same_rho_retained_ascending_credit` 接收真实 `density parentSix radial ascending finiteError coefficientError`，并要求：

```lean
hparent : parentSix ≤ (firstFourteenRawUpper : ℝ) + finiteError
hradial : 0 ≤ radial
hascending : (selectedAscendingFloor : ℝ) ≤ ascending
hfinite : finiteError ≤ (upperReserve : ℝ)
hcoefficient : coefficientError ≤ (upperReserve : ℝ)
hsame : density ≤ parentSix - (radial + ascending) + coefficientError
```

其中 `firstFourteenRawUpper = readableBase - Σ G1..G14`，`selectedAscendingFloor = 790845968550146268433692 / 2^96`，结论为 `density < upperCap`，`upperCap = 3380883/500000`。

这个接收器没有 U0 参数。它证明标量充分条件，不证明真实 parentSix 的 G1–G14 净成本、ascending 积分下界或同 rho 共同参数。单把 U0 常数再包成 hparent 会遗失实际父策略收益。

该标量模块已有 strict/kernel 验收，证据为 `F032S1RetainedAscendingBudget20261206/PUBLICATION.json`。对象 SHA256 `38232de930dbf5c99b9b4517eac817aefb73ee875174052939adef8141049994`。同目录现成对象归档 `F032-S1-retained-ascending-budget-objects.tar.gz`，673452 字节，SHA256 `397719bd6e5dab37e7910a6afdb6ac29f3b06166aaded08387494368f4bc6c8a`。这不等于实际 ascending 积分数值已验收。

## 6. 真实 retained-eighth 供应者及策略边界

供应者位于 verification overlay：

`verification/p1a-line-a-20261130/sources/ImbalancedChen/P4AStageOneRetainedEighthDensity.lean`

source SHA256 `9c567ee21dcb5f6d9d1cbc7b720834d2f9012207d9a1d201b5002c45507df15c`。它 import 原 Full87 tagged source 和原 fourth prime tests。

`exists_original_fourth_retained_eighth_source_gain` 以任意正 `nu eta betaMax` 为开头，依次选择/约束原 r、n、e、chi、q、omega、m、beta、tau 和 N，共用其真实 tagged `Rho`。其核心密度结论为

```text
physicalDensitySum(moduli,Rho) * log N / singularSeries N
 < normalize(raw(parent6 d m N false))
   - (cellIntegral(original seed7) + Σ ascending14 cellIntegral) + eta.
```

同时提供整数 majorant、系数绝对值不超过 1、squarefree/coprime 及严格 `N^(599/1000)` 支撑。`d` 固定为 `sourceData originalRows4 originalAdmission4 e q chi omega`。`parent6` 是 `completePolicy6 actualSaved d m N finite`，并包含真实 saved-sixth/后续 splice；不是自由的第六层预算符号。

`retained_eighth_integrals_le_full87` 用真实核非负证明可以只保留原 seed7 与 14 个 ascending 积分。它不提供 G15/G16 数值下界；该 seed7 也不能改认成 winner9 的 refinement seed41。

供应者已将 tagged/compiler 运输误差合在任意正 `eta` 中。后续若沿用同一已验收命题，可在对应误差账户选择 `eta`；不能再把其中同一已支付运输误差另列为新增欠账。与此同时，这个供应者不替代 parent6 的有限密度预算，也不能把两个独立 reserves 视作同一误差。

### 与 G3 的具体不匹配

当前 S1 特化使用 plain historical `sourceData`；G3 的实际收益则来自 `NewFifthUnion.data` 对第五层行与 owner 的加入，并按 old-policy5 与 union-policy5 的真实 raw 密度差定义。`original_le_union` 仅提供指数比较，不自动给 signed raw 密度顺序。因此不能把另一数据树的 G3 直接扣进 plain-sourceData parent6。

old3 仅读取 e、chi、mesh、omega，故两数据源在 old3 可定义相等；这不推出整个 parent6 或 completePolicy6 相等。此差别是停止直接拼接现有 S1 终端的实质原因，不能由名字接近消除。

## 7. 验收来源和未闭合边界

`S1UpperBudgetAndRetainedEighth20261202/validation-full.json.gz` 记录 retained-eighth 模块 normal/kernel 通过，分别约 9.106s / 25.400s，381680 字节对象 SHA256 为 `787af134b41b6913db8dcf38798e2aca392f41d8f2a4343e20cd950b03d54b89`。历史对象路径为 `/workspace/p1a-s1-upper-20261202/lib/ImbalancedChen/P4AStageOneRetainedEighthDensity.olean`；此为历史 pin，不是本审计重新恢复的对象。

同目录 `source-binding-summary.json` 明确区分：

- retained 积分比较根：23 个项目模块，固定源码对应已匹配。
- 完整 tagged source gain 根：468 个项目模块，`PARTIAL_NOT_CURRENT_SOURCE_CLOSED`，34 项未核合。
- 全部审查470模块中：8 个缓存 source 变体、17 个未绑定生成源码、8 个 source 不可用、1 个对象绑定未解。这 34 项不能用直接模块 source 哈希相同替代。

本轮不恢复这整个 tagged 图；也不将该历史检验计为本轮新积分、F031/F037 闭合或 parent6 净成本完成。

冻结原稿依据沿用已验收 source lock：仓库 `UyNewNas/chen-imbalanced-semiprimes`，commit `b09e5791235ea2249ebc100db9d728251b276efa`；`paper/release-20261106/en/numerical-appendix.tex` 定义原 U0 四成本和两个独立 reserves，`argument.tex` 固定真实 parent 的 gain telescope、同 rho 系数及完整正成本域。本审计复用这些固定对应和已有本地审查，不声称重新进行了外部文献检索。

## 8. 最终审查口径

本轮选定的 finite-positive 源码接口：**PASS**。实际解除的是把完整理想第三项上界传到原有限第三泛函所需的解析阈值和普通 root 身份；该动作仍条件于既有四项 finite certificate 前提。

本审计新编译数、新 kernel 验证数、新数值覆盖数均为 **0**。后续若根线程完成 strict/kernel、五根实际声明 DAG 和对象归档，可以按相应回执更新 candidate 的验收状态；不能从本文推出已经运行。旧 old3 草稿、S1 的 actual parent6/G3 对应及实际 ascending 数值义务均保留其原状态。
