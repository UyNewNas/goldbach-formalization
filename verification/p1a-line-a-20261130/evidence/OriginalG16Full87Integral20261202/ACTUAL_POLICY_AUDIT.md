# 主线 A 实际策略与原强供应者审查

## 1. 范围、版本与证据边界

- 审查日期：2026-12-02（北京时间）。
- 仓库：`UyNewNas/goldbach-formalization`。
- 固定源码 HEAD：`ffa1886656a1bd9f47dde64fdddccabf60fbe898`。
- 方法：依 Goldbach v0.1.6 `references/reuse-first-cost-calibration.md`，精读当前固定源、已有验证记录、原声明类型及证明体，优先复用原强声明。
- 本记录是 **STATIC_SOURCE_REVIEW**。本次审查没有提交 P1 作业，没有重新编译相关终点，没有执行 Git 写入，没有修改 Lean 源码。
- 本记录新增原冻结公式闭合数：**0**；新增 S1 公式闭合数：**0**；新增有限数值行验收数：**0**。
- 本记录不宣称 F031、F034、F037、实际 `hUpper`、同系数分布结论或 S1 严格正计数终端闭合。G16 精确积分桥接的编译、内核回放和依赖验收由本轮独立验证记录记账，不由本静态审查代替。

本次复核使用上一轮的 `s1-main-a/publication/validation-full.json` 与 `source-binding-summary.json`。该回执的来源基线是 `99ce63914c95eed5e6713c0d19049bcbeb4b84bf`；本次另外核对下列关键源码 blob 仍存在于上述当前 HEAD。回执明确 `fresh_whole_branch_build = false`：三个列明模块进行了新普通编译和独立内核检查，传递项目对象被复用并记录指纹，没有全部重建。

上一轮完整 retained/tagged consumer 的 468 个依赖模块仍记录为 `PARTIAL_NOT_CURRENT_SOURCE_CLOSED`，含 34 项未完成来源对应。其来源问题不会因本记录而自动消失。已匹配某个直接供应模块的源码和对象，不能据此推广为它的整个传递图已经完成当前源码闭合。

## 2. 主要结论

当前已验收 tagged 密度 consumer 的固定源码使用历史第五层 `sourceData`，然后接 `parent6` 和 Full87 第八层。较强的原 All22 端点使用 `P4AOriginalNewFifthUnion.data`，在第五层显式加入用于 G3 的新行与新 owner labels，并经过另一个 ordered/finite dispatcher。两个实际策略不能只凭最终常数相同而互换。

另一方面，已存在且已被加载验收的三个共享接口比当前原第四层 consumer 更强：Full87 普通密度增益、第五层有限化误差和实际 compiler rate 都接受任意 `OriginalData`。后续采用原 new5 数据时，应直接复用这些接口；不需要另证一条 S1、15 项或 new5 的 Full87 解析链。

## 3. 当前实际 tagged consumer 与历史 `sourceData`

实际声明：

```lean
ImbalancedChen.P1Full87OriginalFourthTaggedDensity
  .exists_original_fourth_tagged_source_gain
```

其固定源选择：

```lean
let d :=
  P1HistoricalFifthCommonSourceData.sourceData
    P1OriginalFourthArchiveWireSource.originalRows4
    P1OriginalFourthArchiveWireSource.originalAdmission4
    e q chi omega
```

共同的预先参数顺序是 `r → n → e → chi → q → omega → m → beta → tau0/N0 → N/tau`，并保持同一实际 rho：

```lean
let w := (N : ℝ)^(nu * beta^2)
let z := (N : ℝ)^(19 / 96 : ℝ)
let L := (N : ℝ)^(nu * beta)
let moduli := P4AUpperTaggedBetaAttachment.support N N w z
let Rho := P1Full87ActualTaggedCoefficient.rho
  (width r) n d m N N w z tau L
```

其实际密度结论为：

```lean
physicalDensitySum moduli Rho * Real.log (N : ℝ) / singularSeries N <
  raw (parent6 d m N false) N N 0 z *
      Real.log (N : ℝ) / singularSeries N -
    (∑ c : Cell, cellIntegral c) + eta
```

同一声明还保留实际点态 majorant、`|Rho b| ≤ 1`，以及非零系数的 squarefree、coprime 和严格 `N^(599/1000)` 支撑结论。它没有把右端的实际 `raw (parent6 ...)` 替换为 G1–G14 已支付的数值端点。

当前固定源中的数据构造是：

```lean
def sourceData (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) : OriginalData :=
  ⟨e, chi, refinedMesh q, omega, rows4, licensed4,
    P1HistoricalFifthGlobalOwnerGate.globalOwners e q chi omega,
    P1HistoricalFifthGlobalOwnerGate.licensedRows e q chi omega⟩
```

`common_rows5_eq_full_index_bank` 把其 `rows5` 明确连到历史 `ArchiveIndex` 的 licensed-owner 行集。`parent6` 则是：

```lean
abbrev parent6 (d : OriginalData) (m N : ℕ) (finite : Bool) :=
  completePolicy6 actualSaved d m N finite
```

`completePolicy6` 在同一个 `policy5 d` 上拼接 `savedCap`、`elevenCap` 和八个 later stage。此定义链没有加入 `P4AOriginalNewFifthUnion.newRows` 或 `newLabels`。这是一项对所读固定源的静态对象识别；上一轮完整 consumer 的源码/对象对应问题仍按原回执保留。

### 3.1 关键源码锁定

下表的 `verification/...` 路径是仓库内已发布的验证 overlay，不是新假设模块。

| 仓库路径 | Git blob |
|---|---|
| `verification/p1a-line-a-20261130/sources/ImbalancedChen/P1Full87OriginalFourthTaggedDensity.lean` | `4cad34f94d7f12d8637cbbc24fd3c353cd6061b7` |
| `verification/p1a-line-a-20261130/sources/ImbalancedChen/P1Full87ActualTaggedDensity.lean` | `de3603f71ca20dfaf6d56e3fea1c310785e78353` |
| `verification/p1a-line-a-20261130/sources/ImbalancedChen/P1Full87ActualFiniteEighth.lean` | `daec42bdef63d9e2a05556571dec486c9b696f15` |
| `ImbalancedChen/P1HistoricalFifthCommonSourceData.lean` | `5556469d4bf3c502dc681a43f146cdfafc48a746` |
| `verification/p1a-line-a-20261130/sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackLaterPreservation.lean` | `816f890a727911aecc50b4670b1cf85e411727be` |
| `verification/p1a-line-a-20261130/sources/ImbalancedChen/P1SavedSixthFirstKeyBinding.lean` | `c1e69c54ba73b478ca41785e4e592be2bc28178b` |

## 4. G3 必须对应真实的新第五层增益

`P4AOriginalNewFifthUnion.data` 的定义是：

```lean
abbrev original := P4AOriginalCompleteSixthChronology.data

def data (e : ℚ) (q : ℕ) (a : ℝ) : OriginalData :=
  { original e q a with
    J5 := (original e q a).J5 ∪ newLabels e q a
    rows5 := (original e q a).rows5 ∪ newRows e q a }
```

G3 的原实际增益独立定义为两条第五层策略的 raw 差：

```lean
def P4AOriginalNewFifthPhysical.newGain
    (e : ℚ) (q : ℕ) (a : ℝ) (N : ℕ) : ℝ :=
  normalize N
    (rawRoot (policy5 (original e q a) (N : ℝ)) N -
     rawRoot (policy5 (data e q a) (N : ℝ)) N)
```

现有原强声明如下，类型摘自原 namespace，标识符保持原 imports/open 的解析环境：

```lean
theorem exists_ordinary_new_gain (eps : ℝ) (heps : 0 < eps) :
    ∃ e0 : ℝ, 0 < e0 ∧
      ∀ e : ℚ, 0 < (e : ℝ) → (e : ℝ) < e0 →
      ∃ q0 : ℕ, 0 < q0 ∧
        ∀ q : ℕ, q0 ≤ q →
        ∀ a : ℝ, 0 < a → a ≤ 1 / 800 →
        ∀ᶠ N : ℕ in atTop, Even N →
          currentUpperEighteenGains 2 - eps < newGain e q a N
```

`P4AOriginalEarlyHistoricalFloors.split` 进一步给出：

```lean
gain e q a N =
  normalize N (originalFourthSaving (original e q a) N N (cutoff N)) +
  fifthSaving e q a N + P4AOriginalNewFifthPhysical.newGain e q a N
```

因此，已有 G1–G3 的 `historical_payment` 支付的是 enlarged fifth bank 的实际增益。它不能被直接当作 plain `sourceData` 的 G1–G3 支付。`original_le_union` 比较第五层指数；它本身不是 signed raw 密度的单调定理。

这里没有证明“不能建立策略转换”。本记录的结论范围只是：所读原强声明与当前 plain consumer 的实际对象不同；任何跨用都必须供应真实的策略/历史/系数连接，不能通过改名、相同常数或参数化 `hraw16` 代替。

| 仓库路径 | Git blob |
|---|---|
| `ImbalancedChen/P4AOriginalNewFifthUnion.lean` | `2158b9f294b8b8324acfd328998939fb55ab623d` |
| `ImbalancedChen/P4AOriginalNewFifthPhysical.lean` | `8eddff2c16bd4c222f2129f73487546ff7e86d3c` |
| `ImbalancedChen/P4AOriginalEarlyHistoricalFloors.lean` | `698f760ad850539833dcf1ff68e9d202ee5ab840` |

### 4.1 取消 G3 扣减后，这份首 16 项预算不再充分

用 Python `fractions.Fraction` 直接读取 `s1-main-a/P2StageOneUpperBudget.lean` 与其原预算依赖的端点，固定其余 15 槽和两份 reserve，仅取消 G3 扣减。输入为 `readableRawUpper = 676173504088652 / 10^14`、`readableSaving[2] = 136378695993 / 10^14`，以及原精确值：

```text
u = upperReserve
  = 145007961227048312210593427530128000784681
    / 11807308407697609823574244952794825721118720000
```

取消 G3 后的 readable raw 上界为 `6.76309882784645`，加两份 `u` 得 `6.763123390254108042098226383816330163…`。余量定义为 `K - (readableRawUpper + readableSaving[2]) - 2*u`；精确结果为：

```text
D  = 11530574616892197093334223586713696993280000000000000
M1 = -15651489609235039578503918161307192847803802599981 / D < 0
M* = -15639959034618147381410583937720479150810522599981 / D < 0
```

| 端点选择 | 对 K1 = 6.761766 的余量 | 对 K* = 6.761767 的余量 |
|---|---:|---:|
| 原 readable 首 16 槽，仅取消 G3 | `-0.001357390254108042098226383816330163…` | `-0.001356390254108042098226383816330163…` |
| 直接使用原 `baseUpper` 与前 16 个 `savingLower`，仅取消第 3 槽 | `-0.001357390254017996926048859890038992…` | `-0.001356390254017996926048859890038992…` |

第二行同样按 `Fraction` 精确计算；其两份 reserve 后总成本恰为 `39927141834021314937860095876264409117778064517 / 5903654203848804911787122476397412860559360000`，故改用原更精细端点也不能使此候选预算严格支付上述任一上限。**该算术排除仅针对保持其余端点和 reserve 不变、直接放弃 G3 的预算候选，不排除其他合法且已证的增益集合、较强实际成本界或不同预算。**它也不证明其余 15 槽已能用于 plain `sourceData`。本补充没有新增 Lean 声明、P1 作业或内核验收。

### 4.2 不计 G15、仅保留部分真实 G16 下界的成本候选

以下只作下一轮数值工作量校准。**前提仍 OPEN：G1–G14 已合法支付到同一实际策略，四项实际 base 成本与两份原 reserve 的界均成立，并有同一策略上真实 G16 积分的可用下界 `x`。**不计 G15 表示不把其收益计入预算；本计算不删除策略动作，不代替实际非负性/单侧残差和同 rho 连接。

直接从原 readable 表以 `Fraction` 精确求和，有 `B = 680932614173843 / 10^14`、`S14 = 4757472339361 / 10^14`。使用 §4.1 的精确 `u` 后，严格 readable 余量为 `K1 - (B - S14 - x) - 2*u = x - T`，其中：

```text
D2 = 57652873084460985466671117933568484966400000000000000
T  = 575419055903980567693586816551496462967841704673 / D2
   = 0.000009980752478042098226383816330163224052728682380141…
```

故这份固定预算的正余量条件恰为 **`x > T`**；取等号只有零 readable 余量。原 `G16_readable = 1543640141 / 10^14 = 0.00001543640141`，阈值比例精确为：

```text
T / G16_readable =
  575419055903980567693586816551496462967841704673
  / 889952891371524605147711552876012847666900762624
  = 64.6572488817009729885212691561071814… %
```

候选 `x = 12 / 10^6 = 0.000012` 是原 G16 readable 的约 `77.7383256711%`；其两份 reserve 后总成本为 `6.761763980752478042098226383816330163…`，对 K1 留下精确正余量：

```text
116415421109551257906466598651325356628958295327 / D2
= 0.000002019247521957901773616183669836775947271317619858… > 0
```

作为交叉核对，保留完整 G16 readable、完全不计 G15 时，余量为 `0.000005455648931957901773616183669836… > 0`。因此，在上述真实前提及可加积分比较成立后，数值候选可以是一个足够的真实 G16 部分积分下界；本预算不要求同时补全 G15 与 G16 的完整原端点证书。优先搜索已验收的更强下界或可合法组合的部分证书，`x = 12 / 10^6` 只是成本候选，不锁定最终集合、常数或实现。**本节没有证明新的实际 endpoint，没有新增 Lean 声明或验收，没有关闭上述前提或任何主公式。**

## 5. 已接受对象中的三个可复用强接口

以下三个声明对应的模块均在上一轮实际加载对象记录中，且 adjacent source blob 与当前固定 overlay 一致。它们应按 `REUSED_ACCEPTED` 使用既有对象，不计为本轮新数学成果；本记录没有重编这些对象，也没有把这种复用记成完整传递源码闭合。

### 5.1 任意 `OriginalData` 的 Full87 普通密度增益

完整名称：

```lean
ImbalancedChen.P1Full87ActualIntegralGain.exists_ordinary_source_gain
```

完整声明类型：

```lean
theorem exists_ordinary_source_gain (eps : ℝ) (heps : 0 < eps) :
    ∃ r0 : ℕ, ∀ r ≥ r0,
    ∃ n0 : ℕ, ∀ n ≥ n0,
    ∃ e0 : ℝ, 0 < e0 ∧
      ∀ e : ℚ, 0 < (e : ℝ) → (e : ℝ) < e0 →
      ∀ chi : ℝ, 0 < chi → chi ≤ (e : ℝ) / 10 →
      ∃ m0 : ℕ, ∃ N0 : ℕ, 2 ≤ N0 ∧
        ∀ d : OriginalData,
          d.e = e → d.chi = chi → m0 ≤ d.m → d.omega ≤ 1 / 100 →
        ∀ m N : ℕ, N0 ≤ N → Even N →
        ∀ f : Bool, ∀ cap : ℕ, ∀ z : ℝ,
          (N : ℝ)^mu ≤ z → z ≤ (cap : ℝ) →
          (∑ c : Cell, cellIntegral c) - eps <
            (raw (parent6 d m N f) N cap 0 z -
             raw (policy (width r) n d m N f) N cap 0 z) *
              Real.log (N : ℝ) / singularSeries N
```

关键点是 `d` 为全称参数，不要求 `d = sourceData ...`。原 new5 的 `data e q a` 可作为这个参数，分别供应 `e/chi/mesh/omega` 的侧条件。此复用不把原 P4A ordered/finite 策略自动识别为该声明中的 `parent6` 或 `policy`。

### 5.2 任意 `OriginalData` 的第五层有限化误差

完整名称：

```lean
ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePreservation
  .exists_fifth_raw_density_payment
```

完整声明类型：

```lean
theorem exists_fifth_raw_density_payment (d : OriginalData)
    (he : 0 < (d.e : ℝ))
    (hes : (d.e : ℝ) < (3 / 256 : ℝ) / 100)
    (hchi : d.chi < (d.e : ℝ) / 10)
    (h4 : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (h5 : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible
        d.e d.chi d.m d.omega d.J5 r t → t 0 ≤ mu)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧
      ∀ N ≥ N0, Even N →
        |(raw5 d m N false - raw5 d m N true) *
            Real.log (N : ℝ) / singularSeries N| < eta
```

配套已有 `P1SavedSixthFirstKeyBinding.actual_complete6_gain_preserved`，其 `actualSaved` 已实例化原 saved-sixth 行和原 endpoint。该保留等式运输实际增益的有限化误差，不提供 G4 或 later-sixth 的数值下界。不能把误差已付等同于净成本已付。

### 5.3 任意 `OriginalData` 的实际 compiler rate

完整名称：

```lean
ImbalancedChen.P1Full87ActualCompilerPayment.actual_rate
```

完整声明类型：

```lean
theorem actual_rate
    (delta : ℝ) (n : ℕ) (d : OriginalData) (he : 0 ≤ d.e)
    (h4 : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (h5 : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible
        d.e d.chi d.m d.omega d.J5 r t →
          t 0 ≤ VariableEnvelope.mu)
    (m : ℕ) :
    WallRate (count n d m) (keep delta n d m) (tag delta n d m)
```

后续只应供应实际 new5 数据的 `h4/h5`，并复用原 width/payment 工具。另一个现有声明 `P4AFull87UnionCompilerPayment.union_paid` 服务于 `P4AOriginalFull87DataPolicy`；其存在不能免除与当前 P1 实际策略的身份连接。

### 5.4 源码与对象指纹

三者源码位于仓库前缀 `verification/p1a-line-a-20261130/sources/ImbalancedChen/`。

| 模块 | Git blob | 源码 SHA256 | 已加载 olean SHA256 |
|---|---|---|---|
| `P1Full87ActualIntegralGain.lean` | `bd7da28df480864472a25c4bde001fb426af9ebc` | `8b565cf3833b2d2cf1888c24f9fc189f50a50d2a9c4c8afa20b60b8a08123189` | `148e842477d3d6ce432450e6449ba97652c5485b01ebd8a76a5a57e2cb1d9810` |
| `P1HistoricalFifthFiniteFallbackArchivePreservation.lean` | `c8c1e29e0426a0b8840320f6209a5c4992e3d3c7` | `172883cdad15b119879cff52585d23f7ff80ceae15582814e6ed4f83a45559bb` | `bd1a3439b7efb38f02465346671a84259d472f0986ab76bb94430fc82be80315` |
| `P1Full87ActualCompilerPayment.lean` | `f5082f06f47be84b3a79dcc1dbbedee2131a89a6` | `de6e3067b9996224bae2bebd9af9075508bedf5ee407147e20ab1ea2acd17d68` | `6c540bbe42afc21457eebc8e46bf1bda583640834c86f26c85202b0431033c91` |

这些指纹来自真实旧回执，不是本次新编译结果。旧回执工具链为 Lean 4.33.0-rc1，Lean commit `62eed1db4d67327ec8120be05f1a1b0847d74561`，Mathlib commit `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

## 6. 原 G1–G14 与完整 new5 链的复用位置

以下均已找到具体证明体，不依赖旧状态表的 `OPEN` 或 `SOURCE_ONLY` 标签判断数学状态。它们的验收范围必须另外核对；本次读取的 prior receipt 未包含所有这些模块，不能仅凭源码存在报已接受。

| 项目 | 现有原声明 | 实际对象 |
|---|---|---|
| G1 | `P1OriginalFourthCofinalGain.exists_cofinal_original_fourth_gain` | `originalFourthIntegral (NewFifthUnion.original e q omega)` |
| G2 | `P5OriginalFullFifthFloorIntegral.original_fifth_endpoint_sub_reserve` 与 `P4AActualRefinableArchivePayment.exists_refinable_actual_archive_payment`，再接原 ordinary mean | 历史第五层实际积分及其完整 reserve |
| G3 | `P4AOriginalNewFifthPhysical.exists_ordinary_new_gain` | old fifth → enlarged fifth 的实际 `newGain` |
| G1–G3 | `P4AOriginalEarlyHistoricalFloors.historical_payment` | union 数据的历史普通 root → `policy5` |
| G4 | `P4AOriginalOrderedSavedGain.exists_original_G4` | corrected ordered third、enlarged fifth 上的实际 saved increment |
| G5–G6 | `P4AOriginalFiniteFallbackJointGain.gains` | 实际 finite fallback bank 与最终 dispatcher 的 raw 差 |
| G7 | `P4AOriginalElevenOrderedPayment.exists_original_G7_ordered_payment` | 同一 union bank 的 ordered gain |
| G8–G14 | `P4AOriginalOrderedLaterPaid.exists_original_later_payment` | 七个原槽经八个 chronological updates 的实际总增益 |
| 已付第六层与实际正 root | `P4AOriginalFiniteAll22PaidSixth.exists_common_root_and_paid_sixth` | 共同参数、共同实际差分；未把其余项假设为已付 |

原强终端已经存在：

```lean
P4AOriginalFiniteAll22CofinalCoefficient
  .exists_cofinal_same_coefficient_density_and_count
```

其上界为：

```lean
(currentK - densityReserve - exactSlack + eta) *
    (singularSeries N / Real.log (N : ℝ)) -
  p4aActualPresieveCorrection
    (F (bank m) (width r) n (data e q a) omega N)
    N N ((N : ℝ)^omega) (cutoff N)
```

同一声明保留同一 `Q/rho` 的 compiler expense、实际 `physicalDensitySum`、严格支撑与含真实 `realPhysicalDistributionError` 的 `RealB` 计数不等式。该原强端点不需要为了放宽到 S1 常数再复制一条同类终端。

但其 `Nineteen` 上游通过 `P4AOriginalR17Full87SavedEndpoint.original_ordinary_saved` 消费完整八个第八层槽，含 G19。没有完整数值验收时，不能以该强声明的源码存在跳过相关实际数值证明。若保留较小增益集合，仍要在同一实际策略上证明被保留的积分下界和未计部分的合法单侧处理。

| 重要原模块 | Git blob |
|---|---|
| `P1OriginalFourthCofinalGain.lean` | `4ae5f14fffdf1e97d0fd0ebb64084ae6705c98cc` |
| `P5OriginalFullFifthFloorIntegral.lean` | `ff56f7b61e4941398967228aea0d5ba3b6ac47bb` |
| `P4AActualRefinableArchivePayment.lean` | `14880c704e69a14e71b1f50c2b577646803e95ab` |
| `P4AOriginalOrderedSavedGain.lean` | `97c0595fda739e528012365e2b565b67f5004621` |
| `P4AOriginalFiniteFallbackJointGain.lean` | `fad727a357ca6965b7a481702614ed4b919fc2b8` |
| `P4AOriginalElevenOrderedPayment.lean` | `854528d31fb418fd0abc769ef16f7046230e1f00` |
| `P4AOriginalOrderedLaterPaid.lean` | `1541b581431d83d1535eff1e6463604db4c894bb` |
| `P4AOriginalFiniteAll22PaidSixth.lean` | `cdef0be4f600a2cb88be6acd756e3d451c9eb40a` |
| `P4AOriginalFiniteAll22Nineteen.lean` | `abadf4d9fbbec16085deb732f4e3388e35500218` |
| `P4AOriginalFiniteAll22CofinalCoefficient.lean` | `dcbc30e0069583297b47c661580be2f112a53636` |
| `P4AFull87UnionCompilerPayment.lean` | `8990898c3722197c0c867043d0779ae6b17ce8d2` |

以上模块均在仓库 `ImbalancedChen/` 下。

## 7. 最小剩余实例化与连接义务

1. **先固定将被终端消费的实际策略与同一个 rho。** 保留 plain `sourceData` 时，不能直接扣 G3；采用原 new5 数据时，不应再把它称为原 plain `sourceData`。
2. **直接实例化已接受的通用 Full87 积分增益。** 对 `d := P4AOriginalNewFifthUnion.data e q a`，供应 `d.e = e`、`d.chi = e/20`、共同 mesh 下界和 `d.omega ≤ 1/100`。不另建解析增益框架。
3. **供应真实 new5 数据的 `h4/h5`。** `h4` 是第四层 licensed 行的 Geometry；`h5` 是 union 第五层每个 eligible 行都满足 `t 0 ≤ mu`。旧 bank 和新 bank 必须按实际 union 分支处理。本次没有把这些具体实例化当成已完成证明。
4. **连接原 P4A ordered/finite 支付与实际使用的 parent/policy。** 比较源、当前父节点、历史测试、有限 cap、signed occurrence/carrier 和真实 rho。指数单调性、同名字段或相同数值预算均不能代替该连接。
5. **保持共同选择顺序和误差预算。** 复用原声明的 cofinal 参数顺序及既有有限化/编译支付，避免为每个阶段重复付同一 reserve，也避免在 N 之后另选供应者。
6. **按真实积分语义决定充分增益集合。** G1–G16 是候选集合而非强制集合；可以合法复用已接受的较强成果，但完整 G19 或 whole-All22 不能由部分进度推断。
7. **完成最终实际消费链的来源对应和必要验收。** 未变化、已验收的对象应复用；未定位回执的旧源码属于待核对的原证明，不应自动归类为新数学缺口。当前完整 tagged consumer 的 34 项未对应问题另行保留。

本轮 G16 精确积分桥接适合作为独立必要祖先：它把原 14 项 source-density 积分连到 Full87 对应的 `cellIntegral`，能服务任意 `OriginalData` 的现成解析接口，不需要先复制 S1 策略。该桥接是否通过普通编译、独立内核、公理审计与来源依赖验收，必须引用本轮 root 生成的实际回执。

## 8. 可复查来源

- [固定源码 HEAD](https://github.com/UyNewNas/goldbach-formalization/tree/ffa1886656a1bd9f47dde64fdddccabf60fbe898)
- [实际原第四层 tagged consumer](https://github.com/UyNewNas/goldbach-formalization/blob/ffa1886656a1bd9f47dde64fdddccabf60fbe898/verification/p1a-line-a-20261130/sources/ImbalancedChen/P1Full87OriginalFourthTaggedDensity.lean)
- [原 new5 数据](https://github.com/UyNewNas/goldbach-formalization/blob/ffa1886656a1bd9f47dde64fdddccabf60fbe898/ImbalancedChen/P4AOriginalNewFifthUnion.lean)
- [通用 Full87 积分增益](https://github.com/UyNewNas/goldbach-formalization/blob/ffa1886656a1bd9f47dde64fdddccabf60fbe898/verification/p1a-line-a-20261130/sources/ImbalancedChen/P1Full87ActualIntegralGain.lean)
- [通用第五层有限化误差](https://github.com/UyNewNas/goldbach-formalization/blob/ffa1886656a1bd9f47dde64fdddccabf60fbe898/verification/p1a-line-a-20261130/sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackArchivePreservation.lean)
- [通用实际 compiler rate](https://github.com/UyNewNas/goldbach-formalization/blob/ffa1886656a1bd9f47dde64fdddccabf60fbe898/verification/p1a-line-a-20261130/sources/ImbalancedChen/P1Full87ActualCompilerPayment.lean)
- [原 full/new5 同系数密度与计数端点](https://github.com/UyNewNas/goldbach-formalization/blob/ffa1886656a1bd9f47dde64fdddccabf60fbe898/ImbalancedChen/P4AOriginalFiniteAll22CofinalCoefficient.lean)
- 本地已发布证据副本：`/workspace/scratch/05fc535c8d80/s1-main-a/publication/validation-full.json`、`source-binding-summary.json`、`declaration-dag.json`。

**归档状态：STATIC_SOURCE_REVIEW；没有新增编译验收，没有主公式或终端闭合主张。**
