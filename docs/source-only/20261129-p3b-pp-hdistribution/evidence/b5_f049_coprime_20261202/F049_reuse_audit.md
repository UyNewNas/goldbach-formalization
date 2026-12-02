# F046–F049 原式、实际质量供应者与严格端点审查

状态：源码复用审查完成；新增端点文件为 **SOURCE_ONLY / 未编译候选**，由 root 统一编译、声明图审计、独立内核回放。本文不宣告新的公式 PASS。

## 1. 锁定来源与本轮范围

- 当前 B 分支提交：`a87d67baf3f2c95b548695870e027da820a7a02f`。
- `short`：`3d34cbc3cd9982c6664e3666f6edf6299f45a458`。
- 冻结稿：`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，`paper/release-20261106/en/argument.tex`，Git blob `90234d94460f1d7d59982635d7bf54c9b19250da`。
- 原式位置：argument 1124–1166，F049 标签 `eq:current-bad-mass` 在 1155；F048 标签 `eq:current-pair-measure` 在 1138。
- 技能版本 0.1.5，默认 S1 为 `b=3/4`；本质量供应者实际已经覆盖更强的全部 `0<b<1`，不存在为了 S1 重写质量定理的需要。
- 所有已下载本轮主线源码的实际 Git blob 与字节 SHA256 见 `source_manifest.json`。冻结 TeX 的 CRLF 已按 Git blob 还原核对。

`FORMULA_SUPPLIER_MAP.tsv` 的 F046–F049 当前均仍列 S06 / `conditional-signed-PP-and-density`，主入口固定到旧 `dev@477b2a329d47e33a0e38a986e229fecb5cbf68fc` 的 `P4BDirectPPUpperAssembly.lean`，blob `82ecc7cb47e17873c05a1fb39fad30b8a3f454e6`。`PROOF_SUPPLIERS.md` S06 同样把 hdensity、hUniformPP 等列为未偿还义务；没有声称 F049 单独已验收。这个总消费者状态不能遮蔽现成的无条件质量子供应者，但也不能仅凭源码存在改成 PASS。

## 2. F049 与实际对象的精确绑定

令

\[
\beta=\frac b{1+b},\qquad
J_b=\int_0^1dy\int_\beta^{1/2}\frac{dt}{t(1-t)}
=\log(1/b).
\]

冻结稿取 `1/2<b<1`，先丢弃 `m<2N^(1−κ)` 的可忽略部分，再处理 `m=rq`、`r,q` 为素数、`r≤q`、`q^b<r` 的实际无筛源。现有主线源定义为

```lean
def realHalfProductSource (b : ℝ) (N : ℕ) (T : ℝ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun m =>
    T ≤ (m : ℝ) ∧ RealOrderedBadReceiver b m

def manuscriptHalfProductCutoff (κ : ℝ) (N : ℕ) : ℝ :=
  2 * (N : ℝ) ^ (1 - κ)
```

精确 pair 定义的 membership theorem 为：

```lean
theorem ImbalancedChen.mem_realHalfProductPairs
    {b T : ℝ} {N r q : ℕ} :
    (r, q) ∈ realHalfProductPairs b N T ↔
      Nat.Prime r ∧ Nat.Prime q ∧ r ≤ q ∧
        (q : ℝ) ^ b < (r : ℝ) ∧
        T ≤ (r * q : ℕ) ∧ r * q ≤ N
```

有实际乘法双射，而非把自由权函数称为无筛质量：

```lean
theorem ImbalancedChen.realHalfProductPairs_card_eq
    (b : ℝ) (N : ℕ) (T : ℝ) :
    (realHalfProductPairs b N T).card =
      (realHalfProductSource b N T).card
```

该证明使用已排序素因子的唯一性，包括 `r=q`。因此没有额外因子 2、因子见证多重计数、或奇异系数。尺度是 **N/log N**，不把 H_N 或 singularSeries 掺入质量。

### 已有全 b 无条件主供应者

```lean
theorem ImbalancedChen.tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers
    {b κ : ℝ} (hb : 0 < b) (hb1 : b < 1) (hκ : 0 < κ) :
    Tendsto (fun N : ℕ =>
      ((realHalfProductSource b N
        (manuscriptHalfProductCutoff κ N)).card : ℝ) /
          ((N : ℝ) / Real.log (N : ℝ)))
      atTop (nhds (Real.log (1 / b)))
```

当前文件：`ImbalancedChen/RealHalfProductMassSuppliers.lean`，94–103 行。无 hPNT、hMertens、hDensity、hPP 入参。它将 `RealHalfProductMassSplit` 中的条件质量证明接到固定依赖的两个真实供应者：

- `AnalyticNumberTheory.PrimeDistribution.primeCounting_asymptotic_real`；
- `MathlibNt.SieveTheory.MertensTheorem.tendsto_weightedPrimeReciprocalLogSum`。

后一输入通过 `realPrimeReciprocalLogIntervalSum_eq_weightedPrimeReciprocalLogSum` 的 `rfl` 等式适配严格左端、包含右端的实际 reciprocal-prime 区间；不是相似名字推定同一对象。连续核是 `1/(1-u)`，在 `[b/(1+b),1/2]` 无极点。

直接消费该无条件质量定理的已有声明是：

`ImbalancedChen.P3BSmoothOuterMass.eventually_smoothPhysicalPairOuterRamp_mass_le_of_strips`。

它在源码 49–54 行调用质量极限，为实际 `smoothPhysicalPairOuterRamp` 取得 `(log(1/b)+δ) N/log N` 预算。后续 `P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_actual_smooth_logCube` 已内部供应全部实际 wall 预算；A 的 density 和实际 signed PP 仍为入参。因此 F049 质量不应继续挂在“等待 signed PP”下，也不能用它宣告 F050/hUpper 已闭合。

### 已有积分供应者

```lean
theorem ImbalancedChen.halfProduct_integral
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (∫ u in (b / (1 + b))..(1 / 2 : ℝ),
      1 / (u * (1 - u))) = Real.log (1 / b)

theorem ImbalancedChen.realHalfProductMass_integral
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    (∫ u in realHalfProductMassAlpha b..(1 / 2 : ℝ),
      (1 / (1 - u)) / u) = Real.log (1 / b)
```

第一条直接对应 F049 内积分的原式；第二条是实际 Mertens proof 消费的同一积分拼写。第一条以 `log u−log(1−u)` 为原函数，严格检查区间内两分母正性。外层 y 积分为常数在 `[0,1]` 上积分，长度 1，可在核验文件用 `example` 化简，不新增供应者。

## 3. 唯一必要补项：严格 product=N 端点

原稿 `0<y<1` 对应 `m<N`；已有源使用 `m≤N`。这不涉及新的 PNT。令 `S=realHalfProductSource b N T`，其每个元素均 `≤N`，则

\[
S_{<}=\{m\in S:m<N\}=S\setminus\{N\},\qquad
0\le |S|-|S_{<}|\le1.
\]

除以 N/log N，差趋于零，所以严格端点的实际源仍有同一极限。当前主线 `retainedRealBadReceivers_eq_realHalfProductSource_filter` 已把实际 additive-prime 消费者写为 `m<N ∧ Nat.Prime (N-m)`，故既有 hUpper 路线不会错误计入 m=N；此次补项使 F049 自身的总质量陈述也与原稿严格端点逐类型吻合。

按 root 后续授权，新增候选文件 `RealHalfProductMassEndpoint.lean`，仅三个声明：

1. `realHalfProductSource_filter_lt_eq_erase`：实际源的 filter/erase 恒等式。
2. `realHalfProductSource_strict_endpoint_error`：实际两个基数之差的绝对值 ≤1。
3. `tendsto_realHalfProductSource_strict_manuscriptCutoff_mass_of_suppliers`：直接接现有全 b 质量定理，得到实际 strict 源的 Tendsto log(1/b)。

第三条结论为：

```lean
Tendsto (fun N : ℕ =>
  (((realHalfProductSource b N
    (manuscriptHalfProductCutoff κ N)).filter (fun m => m < N)).card : ℝ) /
      ((N : ℝ) / Real.log (N : ℝ)))
  atTop (𝓝 (Real.log (1 / b)))
```

其假设仍只有 `0<b`、`b<1`、`0<κ`。单位误差直接复用 `eventually_manuscriptHalfProductCutoff_add_one_le_massScale`，因 cutoff 非负，已有 `cutoff+1` 预算蕴含 1 的预算。没有新增独立渐近框架、平方恢复、二维质量包装或 b=3/4 常量包装。

候选首版 SHA256：`0731ebc6251ac8db5663fda77ed6680f757f950fb77b32802cb4f3f541d5901e`。此哈希只指子代理提交 root 编译前的文件；若 root 修订，须以最终验收 hash 为准。

### 平方不需恢复

所有上述定义与质量证明保留 `r=q`，并由实际 pair/source 双射只计一次，符合原稿“can be retained”。`realHalfProductPairs_fst_mem_primesLE_sqrt` 已给实际 pair 的第一素因子范围；但没有必要再创建对角 O(sqrt N) 定理。特别是 `MassSplit` 中出现的 `π(sqrt N)^2` 是去掉 ordering 后的粗误差包络，不能把它误报为素数平方对角的 O(sqrt N) 估计。

## 4. F046、F047、F048 的独立判定

| 原式 | 当前实际供应者及判定 |
|---|---|
| F046：β=b/(1+b) | `realHalfProductMassAlpha` 正是该定义；`realHalfProductMass_exponents` 给正性、<1/2 与互补指数关系。S1 时 β=3/7。无需新定理或常量 wrapper；这是已有定义覆盖，不新增公式完成数。注意本地名字 `realHalfProductMassBeta` 是互补指数 1/(1+b)，不能把它误当手稿 β。 |
| F047：精确/极限 bad 几何 | `P4BLabelledLogGeometry.geometry_iff_affineRegion` 已给真实 labelled prime tuple 上全部四个精确 affine 墙，保留 strict badness 与其余 closed 墙；上一轮该模块 fresh compile PASS。换回 t=log r/log N、y=rq/N 后，log q/log N=1−t+log y/log N，立即纸面推出原稿两个偏移墙。在固定 η≤y≤C 上偏移由 max(|log η|,|log C|)/log N 控制。此审查未找到已逐类型声明的一般径向 uniform limit；不把 exact affine dictionary 单独提升为原 F047 全范围已验收。 |
| F048：一般二维密度 dt dy/[t(1−t)] | 实际 F049 供应者以 PNT+加权 reciprocal-prime Mertens 直接证明所需总质量。这个特定区域/核的极限并不蕴含任意二维权或径向紧区间上的完整密度定理。原 F048 保持未独立闭合；S1 本次无需为已证明 F049 再建一般二维积分体系。 |

## 5. 既有回执与最小验收集合

`f049_existing_receipts.json` 给出三既有核心模块 `HalfProductGeometry`、`RealHalfProductSource`、`RealHalfProductMassSuppliers` 的完整已记录 import 闭包：24 个项目模块，8 个上一轮 fresh compile、16 个 source-adjacent 匹配缓存。另有 38 个表外导入（含 Mathlib、PNT/Mertens 依赖）显式列出。**这只是模块/import 清单，不冒充 declaration type/value DAG；那部分由 root 在 Lean 环境提取。**

| 模块 | 既有证据 | 源 SHA256 | 对象 SHA256 |
|---|---|---|---|
| HalfProductGeometry | exact-source matching cached object；无本轮单独 replay | `d04e31ea73a853c4fa37e881ef30a748b7f83b8a0e930e0cc2ae231dbb629db1` | `f31eb46f0cc713f53e91264013b2f2a5cb0589a0758683405b1ee71f30fb873c` |
| RealHalfProductSource | exact-source matching cached object；无本轮单独 replay | `0c3211cb72d8f27eb380f57fe5d751f8fc3179cb646c683c1449d450c71c55e7` | `a76bcfccf47277201b499ad23a28fd815a561091487e17ec4db766708389d034` |
| RealHalfProductMass | b4 fresh compile，exit 0，3.535 秒 | `90c809c15ce26cd1f4785b5117e2d8a5dcfdc5720480bc690d198d95f33601f3` | `25611ef2ce2d5599721f05888d0cbfedacaf727de6b6f4ea286b96713b275784` |
| RealHalfProductMassSplit | b4 fresh compile，exit 0，7.299 秒 | `6516890accb0179098fca79f98791adeddad569a858fc69710b87a8d3b92a3ca` | `f9894566be5967ad03927c024c207ca3fabd9e5595ede88362fffe7381223fea` |
| RealHalfProductMassSuppliers | b4 fresh compile，exit 0，4.434 秒 | `fd088cd1597ba6d2a47175c6bcb358387d5e1c5eebca116bcfdd53ea400884ad` | `4ecb41cc2d36f1ff47cb255b0da4501417275a894eb083bf82959c67a019b670` |
| P3BSmoothOuterMass | b4 fresh compile，exit 0，5.715 秒 | `ea8fdd61f71fa008b94e684228b5100e873b30cacdd3f3a85ab44915ea3a5655` | `662e0e2f334864f50b9fb3147ec24dd6178dbb1e9c89b2cc9995d10b1b682c3b` |

上一轮 stage：`/workspace/line-b-phase1-upper-density-20261202-b4`。fresh receipts 位于 `b4_phase1/compiler_evidence/baseline/all_114_successful_compilation_receipts.json`，含实际 lean 命令、日志路径、source/object SHA。

上一轮直接审计的 11 个声明是五层 densityConstant/currentK 终端以及 Phase I 实例，见 `b4_phase1/compiler_evidence/accepted_logs/AuditPhaseIUpper.log`。它们报告 `[propext, Classical.choice, Quot.sound]`，且数学消费链使用本质量供应者。该记录不等同于本轮对质量核心文件的独立 replay；也没有对本文新增 endpoint 候选的任何编译证明。

本轮最小实际验收目标建议：

- 新 endpoint 文件的全部三个声明，尤其 strict 质量根。
- 已有 `halfProduct_integral`、`realHalfProductPairs_card_eq`、`tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers`。
- 记录 `realHalfProductMass_integral` 和两个真实 PNT/Mertens 输入作为 proof dependency；核对 root 导出的 type/value 图，避免只看 imports。
- 对上述实际 source-bound 模块执行 targeted Lean build、`#print axioms`、独立 leanchecker；保留已有依赖缓存的边界，不能称 fresh all-project clean build。

本子代理未提交编译任务、未改已有源、未写 Git 或 short 账本。新源只放在 `b5_mass/` 等待 root 验收。

## 6. Terminal delta

| 字段 | 本轮子任务结论 |
|---|---|
| active root | S1 hUpper(K1) 的必要质量祖先，及原 F049 精确总质量 |
| before | 现成全 b 质量供应者被 short 的总消费者 conditional 状态遮蔽；原文 strict m<N 与已编源 m≤N 尚无独立端点绑定验收 |
| reused | 无条件实际 mass supplier、pair/source 双射、原积分、既有 cutoff+1 微小误差、实际 smooth consumer |
| source progress | 明确既有无条件质量的真实消费链；新增严格单点端点候选，直接返回同一质量根 |
| finite certificate coverage | 0；此任务没有新的有限数值证书 |
| child validation | 全部下载核心源码 Git blob/SHA 校验；既有 b4 编译回执检查。新 Lean 候选未编译、未 kernel replay |
| after, pending root | 仅待 endpoint 候选编译及原/新增声明 source/object/type/value/axiom/kernel 验收；一般 F048 不是本次证明对象 |
| closed frozen formulas in this child result | **0**，直至 root 的实际验收；F049 是可直接推进的验收候选 |
| hUpper residual | A 的真实同 rho density(K1)、B 的实际 signed PP/retained modes 等仍开放；F049 收口不能宣告 hUpper 已闭合 |
