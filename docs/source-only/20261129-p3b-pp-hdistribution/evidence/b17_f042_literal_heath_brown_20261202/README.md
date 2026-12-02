# F042 原始尺度的三阶 Heath–Brown 恒等式

**F042 SOURCE_CLOSED。** 本轮复用已有 Lean 定理，完成冻结公式首次验收，新增冻结公式闭合数为 1。公式源码在 B15 `747b98701dc654d30cf3b512e960cfb76258bdac` 已存在。
[主声明与源码](https://github.com/UyNewNas/goldbach-formalization/blob/747b98701dc654d30cf3b512e960cfb76258bdac/ImbalancedChen/Part3HeathBrownThree.lean#L118)

## 手稿对应

冻结稿 `argument.tex` 的 `eq:current-HB`（第 166–180 行，Git blob `90234d94460f1d7d59982635d7bf54c9b19250da`）在原始大变量尺度 $R$ 取真实截断 $Z=(2R)^{1/3}$，对 $n\le 2R$ 展开 $\Lambda(n)$。

- `heathBrownTruncatedMoebius_apply` 保留实数门槛 $n\le Z$，即 $\mu_Z(n)=\mu(n)\mathbf1_{n\le Z}$。Dirichlet 卷积表示式中的单位元、算术函数常数一和对数分别对应 Lean 的 `1`、`ζ` 和 `ArithmeticFunction.log`。
- `heathBrown_three_exact` 展开 $\Lambda-\Lambda*(\delta-1*\mu_Z)^{*3}$，用未截断 Möbius 逆证明余项因子在 $n\le Z$ 为零，再证明三重卷积余项在 $n\le Z^3$ 为零。三个系数为 $3,-3,1$，即手稿的 $(-1)^{j-1}\binom{3}{j}$。
- `heathBrown_three_at_original_scale` 用 $(2R)^{1/3}$ 的三次方覆盖 $n\le 2R$。`heathBrown_three_windowed` 在原窗口内逐点应用恒等式，在窗口外用原权重为零。审计文件以展开后的三个项分别重验这两个陈述。
  [冻结手稿](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex#L166)

## 实际消费者与验证

`Part3.primeProductSignedError_eq_heathBrownOrders_sub_properPower` 对原有同一 $Q,\rho,W$ 逐原素数槽展开，保留原始完整产品和精确互素均值，并只减一次 proper-prime-power 残差。实际 rank-two 平滑投影在 $R_i=2^{j_i}$ 上使用该声明，沿用 `smoothPhysicalPairOuterRamp`、原附着的 $Q,\rho$ 和同一移位；`projectedChartOrderMass_eq_sum_rough_order_words` 保留两组的实际粗糙门槛及原对数分母。F042 的公式和实际展开均已核对，Full87 的 F043 signed PP 上界仍 OPEN。
[实际投影分解](https://github.com/UyNewNas/goldbach-formalization/blob/747b98701dc654d30cf3b512e960cfb76258bdac/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BActualSmoothProjectedCharts.lean#L30) · [原顺序因子展开](https://github.com/UyNewNas/goldbach-formalization/blob/747b98701dc654d30cf3b512e960cfb76258bdac/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BActualSmoothProjectedOrderWords.lean#L90)

固定 Lean `4.33.0-rc1` 和 Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。5 个 B15 精确源码构建和独立 `leanchecker` 回放全部通过，6 个公开声明的传递公理只含 `propext`、`Classical.choice`、`Quot.sound`。F042 主模块的重编对象与原对象逐字节相同。另 3 个对象保持相同 SHA-256。`P5LiteralHeathBrownOccurrenceWords` 的新对象 SHA-256 与缓存不同，本次以固定 Git 源码的实际重编及独立回放验收。主声明的项目切集为 14 个声明、1 个模块，连同实际消费者的审计覆盖 236 个声明、39 个模块。

旧供应者表 `044e628` 的 F042 状态为 `partial-E1-not-full-PP`。本次在 B15 固定树中核对十份 `FORMULA_ACCEPTANCE.tsv`，均无已接受的 F042 行。
[旧供应者表](https://github.com/UyNewNas/goldbach-formalization/blob/044e628c010e0bc84c233e8ef851ad4cdf39c2d5/docs/FORMULA_SUPPLIER_MAP.tsv#L43)
