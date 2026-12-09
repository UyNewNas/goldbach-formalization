# 主线 A：ORIGINAL 证书 finite positive endpoint 源码审查

日期：2026-12-09（北京时间）。状态：**`SOURCE_REVIEW_PASS`，编译、独立 kernel 与实际声明 DAG 由 root 验收；本文件不作已编译主张。**

本次审查只读取指定候选、当前固定 Git 源及已接受 U0 接口。没有编译、改仓库、筛选或重算数值表。此前 `audit_source.md` 的 old3 路线保留为**未执行候选**；因必要历史导入恢复成本超过本轮有限预算，当前选择改为已缓存 `uniform_approx` 的实际有限正成本祖先。没有把 old3 路线写成已完成。

## 1. 结论

新 `P4AOriginalCertificateFiniteEndpoint.exists_original_certificate_finite_positive_endpoint` 的数学结论，与旧 `P4AActualFinitePositiveEndpoint.exists_original_finite_positive_endpoint` 相同：同一个 e0、m0 同时给出原实际有限第三积分的 compact/tail 上界和普通 root 加有限第三积分的原四槽上界。新增调用参数仅为原 ORIGINAL 验收的 `rows` 与四项有限前提。

没有发现量词倒置、tail 或 quarter 重复计入、上界方向错误、改变积分对象，或将 parent6/G3/物理密度标为闭合的问题。原普通 root 的最小 import 拆分保持同名、同类型、同定义体；第一积分桥仅更换 import，证明体不变。

## 2. 精确数学核对

记 I 为 `actualExtendedThirdIdealFunctional`，F(e,m) 为 `actualExtendedThirdFiniteFunctional e m`，C 为 `originalCompactThirdCorrection`，T 为原 `319683857488126290909150567 / 2^111`，R 为原 `P4ASameRhoCompact.originalOrdinaryRoot`，Q 为原四槽和。

已存在的绝对逼近供应者给出：

\[
\exists e_0>0,\ e_0\le 1/384,\ \exists m_0,\quad
\forall e\in[0,e_0],\ \forall m\ge m_0,\quad
|F(e,m)-I|\le u/4.
\]

候选只调用该供应者**一次**，原样保留 e0/m0 及包含 e=0 的共同参数范围；没有为两支结论另选独立阈值，也没有把 e/m 改成有限样本。

证明先由 `le_abs_self` 得到

\[
F(e,m)\le I+u/4.
\]

随后分别得到：

1. 使用已有真实 `idealFunctional_le_compact_add_Tnew : I ≤ C+T`，推出 `F(e,m) ≤ C+T+u/4`。
2. 使用当前新证书的 `R+I ≤ Q`，推出 `R+F(e,m) ≤ Q+u/4`。

这两个结果是**同一估计的两个用途**；合取不表示将二者相加。第二支没有尝试从 `I≤C+T` 反推 `R+C+T≤Q`。因此避免了将较小的真实完整积分上界错误提升为 compact 加保守 tail 上界的风险。

辅助根 `original_root_add_ideal_le_original_positive_sum` 使用既有精确恒等式

```lean
originalOrdinaryRoot =
  4 / thirdPrefixTheta +
    P2FirstIntegralSeriesSourceOnly.originalFirstIntegral
```

接到已接受 `original_four_costs_le_baseUpper_sum`。私有 `baseUpper_sum_cast_eq_original_positive_sum` 仅把同一原四槽有理数和转为既有实数四槽和；未换成十八项 saving 和，也没有使用 `currentUpperEighteenReserve`。

## 3. 前提、误差与范围

四项前提保持原型及原语义：

```lean
(rows : List Row)
(hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
(hGeometry : ∀ row ∈ rows, GeometryOK row)
(hNumeric : ∀ row ∈ rows, NumericOK row)
(hSum : (rows.map Row.upper).sum = originalRemainderUpper)
```

具体 Lean rows 尚未实例化，四项均未在 Lean 解除；候选没有将 Python 返回值当作证明，也没有新增 axioms、sorry、admit、native_decide 或 unsafe。没有调用者提供的逼近、第一积分、尾项、hparent、G3、saving 或 rho 密度前提。

完整原第三积分含其完整尾项。第一支只出现一个 Tnew；第二支消费完整 I 所在 U0，不重新加入 Tnew。`originalDensityReserve / 4` 属于原 finite-density 账户；单独 coefficient/compiler reserve 未在这里消费。后续若合并其他 finite-density 误差，须从同一个 u 中继续分配，不能因这里有两个结论再支出一次 quarter。

原 `Theta=299/500`、`rho=19/96`、`delta=1/100`、核系数 4、Q80、原分区与 canonical Suzuki 函数全部保留。这里的实际有限积分尚未绑定为最终 parent6 或 tagged rho 的平均；本轮不能声称完成 G1–G14 净成本、G3 同策略问题、retained ascending 数值下界或 F037-S1。

实际无条件 prefix 仍为 18，余积分仍为 11290。此源码新增无条件积分覆盖为 0，F031/F037 仍 OPEN，冻结 F/S1 根闭合仍为 0/0。Python-first / S2 后补大表保持。

## 4. 最小 import 拆分

| 候选 | 与旧源的精确关系 |
|---|---|
| `P4AOriginalOrdinaryRootCore.lean` | 从旧 `P4ACompactBaselineLimit.lean` 搬移 `P4ASameRhoCompact.originalOrdinaryRoot` 的相同定义，仍为 `(2*exp(-gamma)/rho)*suzukiContinuousUpperFactor(Theta/rho)`；没有增加或替换数学公理。最小依赖为既有 `ActualThirdPrefixTailIntegralCore`。 |
| `P4AOrdinaryRootFirstIntegral.lean` | 相对当前 HEAD 只有第一行 import 从 `P4ACompactBaselineLimit` 改为新 Core；所有定义、声明、证明体不变。 |
| `P4ACompactBaselineLimit.lean` | 新增 Core import 并删除移出的原 root 定义；其余源不变。该配套源保证今后源码路径不会重复定义同名 root。 |

**对象所有权边界：** root 定义从旧 Baseline 模块迁移到新 Core 后，旧缓存 `P4ACompactBaselineLimit.olean` 仍是旧声明所有权环境；不能仅凭定义体相同就宣称它可与新 Core 混合载入。当前 finite endpoint 候选的直接路径已避开旧 Baseline。后续若确实导入 Baseline 或其旧包装，应使用相应兼容源码/对象并另外核对，不能把本轮小闭包验收扩大成整条 All22 或 same-rho 包装链已迁移。

## 5. 受审字节与待 root 验收项

| 候选源 | SHA256 |
|---|---|
| `P4AOriginalCertificateFiniteEndpoint.lean` | `d15a7f11fdaffb3cc2ae77901ec483f582c8d6a69e9379a3def48ac1683bc448` |
| `P4AOriginalOrdinaryRootCore.lean` | `cc9f0f9efaa4e75d8f153673b1086f43a5269afbf9f085bca8202ec197fbb419` |
| `P4AOrdinaryRootFirstIntegral.lean` | `442c0878b7e797c57ce4e82d9d05915dbb20ad81aef1badab0f94fe3e690213f` |
| `P4ACompactBaselineLimit.lean` | `22ee36d62af168dfc2b48ad33f9d19e7ef64943d4e18ee64cff25d413fa9c587` |

根目录为 `/workspace/scratch/26b31f583672/f031_u0_next_20261209/candidate_sources/ImbalancedChen/`。

本文件仅给 source review PASS。strict/kernel、已加载声明所属模块、真实依赖和禁用边、源与对象 pin 及恢复结果仍须依据 root 的最终回执。应实际到达当前 U0 四前提根与 `actualExtendedThirdFiniteFunctional_uniform_approx`，不能经旧 full-forest compact 数字入口封口；新结果应描述为**原证书接通实际 finite positive endpoint，仍有四项原证书条件**。
