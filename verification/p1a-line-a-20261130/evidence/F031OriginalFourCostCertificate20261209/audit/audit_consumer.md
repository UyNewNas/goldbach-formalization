# 主线 A / F031 原四成本与真实消费路径审查

日期：2026-12-09（Asia/Shanghai）
固定仓库：`/workspace/scratch/26b31f583672/a-repo`
分支：`codex/p1a-line-a-20261130`
审查 HEAD：`aeb159bad4f4db2824344c70b56a11de919b8362`

## 结论与本轮最小接入

**推荐直接接原字面 F031 的实际对象，恢复 7 个必要旧对象并新增一个具体消费者。** 当前现成 All22 四正项桥虽有匹配的历史 strict/kernel 验收，但恢复其导入闭包需要 58 个缺失对象；其中大量真实密度/半乘积模块与本轮四个实际积分成本的数学证明无关。依照 root 提供的 `RESTORE_DIFFERENCE.json` 逐依赖遍历，只取 `P2OriginalFirstIntegralEndpoint` 得到 7 个缺失旧对象，加一个本轮新消费者共 8 个；这是相对于该现有对象清单的静态差集，不是编译完成声明。

建议本轮消费者直接证明

```lean
4 / thirdPrefixTheta +
  P2FirstIntegralSeriesSourceOnly.originalFirstIntegral +
  actualExtendedThirdIdealFunctional ≤
    ((∑ i : Fin 4, P2OriginalCertificateBudget.baseUpper i : ℚ) : ℝ)
```

并由已接受的 `baseUpper_readable_bound_F031` 得到严格可读界 `680932614173843 / 10^14`。参数只保留上轮的 `rows, hSource, hGeometry, hNumeric, hSum`。原第一积分与完整第三项均直接使用其既有真实定义，first/tail 的实际分析上界不作为新假设；也不引入新模型、新积分核或新的自由成本向量。

此命题就是原 `4/Theta + I1 + I3,c + I3,t`：

1. `P4AAll22AdditionalActualSuppliers20261024zSourceOnly.actualFirstIntegral` 的定义体正是 `P2FirstIntegralSeriesSourceOnly.originalFirstIntegral`。
2. `OriginalThirdFiniteReserveSourceOnly.idealFunctional_eq_compact_add_original_tail` 无参数、无积分等式或可积性假设，精确将既有 `actualExtendedThirdIdealFunctional` 分成原 compact 和原完整尾积分。
3. `thirdPrefixTheta` 不变，归一化 `4 / thirdPrefixTheta = 2000 / 299` 仅为原有理常数计算。
4. frozen `baseUpper` 四个值原样保留，完整 Tnew 只计一次；本轮不把任何 density/compiler reserve 放入 F031 四成本。

**可作为必要的原 F031 实际祖先接受，但状态仍须是 `LEAN_CONDITIONAL_CERTIFICATE`。** 新消费者通过后，其 kernel DAG 证明的是上面字面对象在四个有限证书前提下的界。历史 All22/root 对应证明仍保留已接受记录，但本轮未将缺失的兼容对象导入，因此不能宣称新 DAG 已经经过 `actualPositiveFour` / `originalOrdinaryRoot` 的旧包装，更不能提升为 F037 实际密度闭合。

## 1. 新 compact 端点的确切状态

新模块在 Git 中只存于证据目录，不在主目录同名路径：

`verification/p1a-line-a-20261130/evidence/F031OriginalPythonCertificateAcceptance20261209/lean/ImbalancedChen/P4AOriginalCompactCertificateConsumer.lean`

命名空间 `ImbalancedChen.P4AOriginalCompactCertificateConsumer`，源码 SHA256：

`02efac71a2ffa82175af1842eb39aa3824be38c6c9eacc06cb093642f800d8de`

对象 SHA256：`266a55b848f325b3f6419cc1920f13df3bdf855b0505ac730f0b5929e4e76502`。

已接受的较强端点：

```lean
theorem originalCompactThird_le_original_certificate
    (rows : List Row)
    (hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
    (hGeometry : ∀ row ∈ rows, GeometryOK row)
    (hNumeric : ∀ row ∈ rows, NumericOK row)
    (hSum : (rows.map Row.upper).sum = originalRemainderUpper) :
    originalCompactThirdCorrection ≤ q80 originalMixedUpper
```

其中 `originalRemainderUpper = 144428569432343675334761`，`originalMixedUpper = 144431295236735014372135`；完整 `fixedRows.drop 18` 的 11290 项仍在 `hSource` 中，已接受 prefix18 不变。这个数值界严格强于旧 exact compact slot：

```text
144590669409566793572719 - 144431295236735014372135
= 159374172831779200584 > 0.
```

因此应用 **较强 Q80 定理** 再作一个精确有理数比较，即可得到 `originalCompactThirdCorrection ≤ (baseUpper 2 : ℝ)`。不要从可读小数上界 `11960259849166 / 10^14` 反推更强的旧 Q80 slot。

`STATUS.json`、`VALIDATION.json`、`NEW_OBJECT_IDENTITIES.json` 和 `IMPORT_IDENTITY.json` 确认：两个数学模块与一个诊断模块共六阶段 exit 0；新 consumer 的 strict/kernel 分别为 2.524/9.639 秒；旧对象 96 个哈希复用、重建 0；当前数学 import 对象合计 98。未实例化具体 Lean rows；四个有限前提全部仍未在 Lean 解除；无新增无条件叶数值覆盖。哈希与 Python 数据包本身不充当这些 Lean 前提的证明。

## 2. 可直接消费的第一积分与全尾供应者

### 第一积分

文件 `ImbalancedChen/P2OriginalFirstIntegralEndpoint.lean`，命名空间 `P2OriginalFirstIntegralEndpointSourceOnly`：

```lean
selectedUpperQ : ℚ := 7179974843999672947 / 9444732965739290427392

originalFirstIntegral_le_selected :
  P2FirstIntegralSeriesSourceOnly.originalFirstIntegral ≤ (selectedUpperQ : ℝ)

originalFirstIntegral_le_budget_base_one :
  P2FirstIntegralSeriesSourceOnly.originalFirstIntegral ≤
    (P2OriginalCertificateBudget.baseUpper 1 : ℝ)
```

证明依赖真实 `originalFirstIntegral_polynomial_enclosure 16 16` 与有限有理比较 `polynomial_upper_le_selected`，不是把实际积分值当作输入。当前源码的 SOURCE_ONLY 注释是历史文本；已有 F031ActualRootSplit 的接受审计确实列出 `originalFirstIntegral_le_selected`。本轮恢复对象时仍必须按当前实际编译/缓存结果报告，不能用这份旧审计冒充刚完成的恢复。

### 完整第三项、精确域拆分与尾界

文件 `ImbalancedChen/Part4ActualThirdFiniteDensityReserve.lean`，命名空间 `OriginalThirdFiniteReserveSourceOnly`：

```lean
idealFunctional_eq_compact_add_original_tail :
  actualExtendedThirdIdealFunctional = originalCompactThirdCorrection +
    (∫ t in actualExtendedThirdManuscriptTailRegion 0 (1 / 100),
      actualExtendedThirdOrderedKernel 0 (t 0) (t 1) (t 2))

idealFunctional_le_compact_add_Tnew :
  actualExtendedThirdIdealFunctional ≤ originalCompactThirdCorrection +
    (319683857488126290909150567 / 2^111 : ℝ)
```

后者实际调用 `OriginalThirdTailActualIdealSourceOnly.original_manuscript_tail_integral_le_Tnew`，并保留真实旧 gate 和 `z=1/100` 的原分界。它已经在当前 98 对象闭包中：对象 SHA256 `4aeb621c453268ea501c6644749e48325b7a17c9bf3a204cf5c2da0fc8a8ced5`，210832 B。当前源 SHA256 `91aa5dd39faa277838f7ea26dcdc8886461ef19e61ddca13c288c5a40110164b`。

因此最小新证明只需如下已有事实，最后是线性算术；这里给出的是实现配方，未写新 Lean 文件、未运行编译：

```lean
have hfirst :=
  P2OriginalFirstIntegralEndpointSourceOnly.originalFirstIntegral_le_budget_base_one
have hcompact :=
  P4AOriginalCompactCertificateConsumer.originalCompactThird_le_original_certificate
    rows hSource hGeometry hNumeric hSum
have hthird :=
  OriginalThirdFiniteReserveSourceOnly.idealFunctional_le_compact_add_Tnew
-- 把 hcompact 用精确 norm_num 比较接到 baseUpper 2。
-- 归一化 thirdPrefixTheta，展开四个固定 baseUpper 槽的有限和。
-- 以 hfirst、hcompactSlot、hthird 合成原字面 F031 不等式。
-- 将已接受的 baseUpper_readable_bound_F031 从 ℚ 映到 ℝ，得到严格可读界。
```

也可输出完全展开的四实际项定理；只需用 `idealFunctional_eq_compact_add_original_tail` 和 `ring` 改写同一个端点，不另建定义。保留上述三个实际供应者为新 DAG 必需依赖，尤其不要只审计常数比较而漏掉 `originalFirstIntegral_le_selected`、原全尾界和实际 compact consumer。

## 3. 恢复差集：7 个历史对象，不是 58 个

下表由 root 保存的 `RESTORE_DIFFERENCE.json` 的导入图计算；该清单的对象可用性由 root 实地读取，本审查没有调用远端或重新探测编译环境。

| 顺序 | 必须恢复的旧模块 | 当前源 SHA256 |
|---|---|---|
| 1 | `ImbalancedChen.ActualThirdOriginalFixedpointClippedChord` | `2946c73ba42798c1149781974194d6f0a08b3133f1e54012beba9fb21141e386` |
| 2 | `ImbalancedChen.ActualThirdOriginalRoundedNewOperations` | `c5763c8ddfe5754997a1bc98f16a26e808149f8d578a7be6ef75b089630dc63f` |
| 3 | `ImbalancedChen.ActualThirdOriginalPositive256Log` | `30ba4a50ec40bce79cb7db1c35ecad2b694ba1e21cb2e2d8a9855f773bf833a1` |
| 4 | `ImbalancedChen.P2FirstIntegralSeries` | `e60dfa8e5e76d8c335b09f531b199dea4cb56b1d9b348a6555f3380e5bf5f941` |
| 5 | `ImbalancedChen.P2FirstIntegralPolynomialEnclosure` | `99adc3690de755e1732ec537d60f59a1a5d1f1852c4a3ebf484c94887e67e7b2` |
| 6 | `ImbalancedChen.P2OriginalCertificateBudgetAssembly` | `2f963aa3f4eae82a466c72e8ffe1ffc3370af15efcdde692e797b78d2d3810bc` |
| 7 | `ImbalancedChen.P2OriginalFirstIntegralEndpoint` | `80e2e221cee1d16a68b6864114fcd57bb186773d91ba4304fe3e1d084470a1ec` |

递归边界中的项目对象只有 `ActualUpperDensityAssembly`（余者是列明的 Mathlib imports）。`P2OriginalFirstIntegralEndpoint` 本身已导入 `P2OriginalCertificateBudgetAssembly`，所以该路线仍能复用 frozen `baseUpper` 与已接受 F031 标量和；无需复制成本表、绕过该接口或新建数值框架。

root 的本轮取证消息另说明：Slava 指定目录中相关旧对象不存在，P1/P2 当次 `system_info` 为 429。这里仅据此选择更窄恢复目标；不把网络状态当作任何数学证据，也不声称这 7 个对象已经恢复成功。

## 4. 历史 All22 桥可复用，但不应强行扩大本轮恢复闭包

文件 `ImbalancedChen/P4AAll22ActualCompactPositiveBinding.lean`，命名空间 `P4AAll22ActualCompactPositiveBindingSourceOnly`：

```lean
def actualCompactThird : ℝ :=
  OriginalThirdFiniteReserveSourceOnly.originalCompactThirdCorrection

def actualPositiveFour : ℝ :=
  4 / thirdPrefixTheta + actualFirstIntegral + actualCompactThird +
    actualOriginalThirdTail

theorem actualPositiveFour_eq_original_root_add_third :
  actualPositiveFour =
    P4ASameRhoCompact.originalOrdinaryRoot + actualExtendedThirdIdealFunctional

theorem actualPositiveFour_le_certified_costs_add_actual_compact :
  actualPositiveFour ≤
    (2000 / 299 + 7179974843999672947 / 2^73 +
      319683857488126290909150567 / 2^111 : ℝ) + actualCompactThird
```

后一个定理没有 compact 数值前提，确实已经支付另外三个原成本。若原对象可用，最短证明就是直接接新 compact；其接受证据是 `evidence/F031ActualRootSplit/receipt.json`：normal PASS、kernel PASS，两个所列根在公理审计清单中，公理仅标准三项。当前 source SHA256 `2f6fdd1f42f6892adc7031524cfad2221667848404f0f93c019978cb8bf5874f` 与收据一致；object SHA256 `10bf5a44a8c5ec2518aee63c129e2834d766b07c25d647f444d3c85a029ae360`。

对应 ordinary-root 字典也已接受：`P4AOrdinaryRootAll22Dictionary20261024zSourceOnly.originalOrdinaryRoot_eq_constant_add_all22_actualFirstIntegral` 结论为原 root 等于 `4/Theta + actualFirstIntegral`，没有额外假设。其 source SHA256 `4bc9be56041ae14de685f8bd21cc66f4815dabe0cd70cd4d81c0cad7c714a3d0`，object SHA256 `2ffbeae00a96aba160881191d420809c7bd888fd48a7572ea4d3d36e4d39f26f`。

这些源与历史验收足以说明最小字面命题保留原对象。它们没有让缺失对象自动出现在新 import context 中。当前 98 对象清单并不包含 All22 binding、root dictionary、first endpoint 或 budget module；不能把整个接入写成“只复用了原 96 对象”。

### 已接受的 exact 四槽和

文件 `ImbalancedChen/P2OriginalCertificateBudgetAssembly.lean`，命名空间 `P2OriginalCertificateBudget`：

```lean
baseUpper_sum_F031 :
  (∑ i, baseUpper i) =
    (5285728388805867881866768249097336653 /
      776248380350956730465309201218404352 : ℚ)

baseUpper_readable_bound_F031 :
  (∑ i, baseUpper i) < (680932614173843 / 10^14 : ℚ)
```

不要把旧 F036 收据的 source SHA `00bbbb47…` 当作当前源。后续 `F031Q80NumericBlocks/receipt_full_table.json.exact_frozen_scalar` 验收的是当前 SHA256 `2f963aa3f4eae82a466c72e8ffe1ffc3370af15efcdde692e797b78d2d3810bc`，对象为 `de341cd2eb69bffbd1d7c9644aed9869c866a9f7543f5bf72181e3f9ef235aac`；normal/kernel/audit 均 exit 0。这两个标量定理还在 `F032S1RetainedAscendingBudget20261206/PUBLICATION.json` 所列同源同对象恢复中重新验证过。其 `ActualUpperDensityAssembly` 边界对象为 `ba9e037fa16dfb9e27ae88171f13e913cf100705061f8a6e33e6134fdea32c56`。

## 5. 不可据表面名称直接复用的旧“完成”包装

| 当前源码 | 实际依赖与问题 | 本轮结论 |
|---|---|---|
| `P4AOriginalFourPositiveEndpoints.lean` | `actual_compact_third_le_original_slot` 使用 `P2OriginalCompactWholeFunctionalEndpointSourceOnly.original_compact_le_historical_upper`；原文明确旧两百万 split 候选未求值 | 不导入它代替新条件证书消费者 |
| `P4AActualFinitePositiveEndpoint.lean` | 进口上一个模块，`exists_original_finite_positive_endpoint` 继承旧 compact 依赖 | 可参考类型，不能把表面无假设当作本轮接受证据 |
| `P4AActualJointDensitySchedule.lean` | 进口 `P4AActualFinitePositiveEndpoint`，并以其结果取得 finite-positive 项 | 不作为已打通 F037 的现成入口 |
| `P4AOriginalFull87JointPhysicalBudget.lean` | 经 `P4AOriginalFull87SlotTwoFive` 再到上述 joint schedule；结论还显示实际 sourceBound、pendingMass、presieve correction | 既不是 K 密度结论，也不能用新 compact 自动解除全部历史依赖 |

这些历史源不应原地覆盖来制造兼容。新消费者应在新命名空间中仅组合上述已验收实际供应者；这与重新实现分析桥不同。

## 6. 有限第三项与 reserve 的已接受接口

以下接口已经可用；若本轮只做 F031 字面理想成本无需再包装一次。若后来需要有限功能量，可以直接消费它：

```lean
finiteFunctional_le_compact_add_Tnew_add_original_density_quarter :
  ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 / 384 ∧ ∃ m₀ : ℕ,
    ∀ e : ℝ, 0 ≤ e → e ≤ e₀ → ∀ m : ℕ, m₀ ≤ m →
      actualExtendedThirdFiniteFunctional e m ≤
        originalCompactThirdCorrection +
          (319683857488126290909150567 / 2^111 : ℝ) +
          originalDensityReserve / 4
```

共同 `e₀,m₀` 先于后续 `e,m,N`，不能以另选参数的上界替换。该供应者只用原 density reserve 的 `u/4`；其余 `3u/4` 与独立 compiler reserve 仍是原账目。完整 F031 的 Q80 mixed bound 不包含这两份 reserve。

另有 `P4ACompactPhysicalIntegralLedger.exists_actual_physical_density_le_original_integral_ledger` 源码，按一个固定 compact policy 给出 physical density ≤ `(originalOrdinaryRoot + originalCompactThirdCorrection + Tnew + u/4 + eta) * C_N/log N`，并保留 `epsilon ≤ 2*e`、`epsilon² ≤ rho`、共同大偶数阈值。它没有 K/All22 结论。本审查未在所核定的当前 A 验收记录中绑定其直接 source/object，因此不把该源当作本轮已接受物理端点。

## 7. F037 的实际现成接收端及仍需的前提

冻结锁 blob `ede7cb601ddd34ef54df660cf9fac2aaf4dcd375` 第 37 条是实际同一系数

`sum_q rho_up(q)/phi(q) ≤ (K + o(1)) C_N/log N`。

四个实际成本是其必要祖先，不能单独推出该同一 rho 的密度界。

### 7.1 原 All22 标量/系数接收端

`P2OriginalCertificateBudget.compiled_density_of_component_errors` 已有精确接口。除实际四正项定向界 `hb` 外，它还要求：

- 22 个实际 saving 的定向下界 `hs`，且这些是待消费的真实 saving；
- 全部定向误差和 `herr < upperSlack`；
- 同一 `small/rough` 支撑与 beta± 的实际密度控制 `hminus/hplus`；
- 同一 raw coefficient 的物理密度界 `hraw`；
- 同一 compiled/raw coefficient 的加权绝对差 `hcompiler`，使用另一份 reserve。

新 F031 仅给正成本部分，不能把 `hraw`、`hcompiler` 或实际 saving 身份替换成一份 Python 总数。该函数已经是所需代数组装器，无须再创建一个名称不同的自由成本包装。

### 7.2 S1 retained-ascending 的已接受标量接收端

文件 `ImbalancedChen/P2StageOneRetainedAscendingBudget.lean`。此处只列现有接口，不启动 G15/G16 工作：

```lean
theorem upperCap_of_same_rho_retained_ascending_credit
    (density parentSix radial ascending finiteError coefficientError : ℝ)
    (hparent : parentSix ≤ (firstFourteenRawUpper : ℝ) + finiteError)
    (hradial : 0 ≤ radial)
    (hascending : (selectedAscendingFloor : ℝ) ≤ ascending)
    (hfinite : finiteError ≤ (P2OriginalCertificateBudget.upperReserve : ℝ))
    (hcoefficient : coefficientError ≤ (P2OriginalCertificateBudget.upperReserve : ℝ))
    (hsame : density ≤ parentSix - (radial + ascending) + coefficientError) :
    density < upperCap
```

`F032S1RetainedAscendingBudget20261206/PUBLICATION.json` 记录 source SHA256 `11bc8ae0378131b1810ec43df4f1ce1cf6b1ced7e0092dcf7f76d8a6ee1acc95`，object `38232de930dbf5c99b9b4517eac817aefb73ee875174052939adef8141049994`，strict/kernel PASS。它是有明确六个真实输入的标量接收器，不产生 physical coefficient。

### 7.3 真正的原同 rho 来源增益桥

`verification/p1a-line-a-20261130/sources/ImbalancedChen/P4AStageOneRetainedEighthDensity.lean` 的 `exists_original_fourth_retained_eighth_source_gain` 只接受 `nu, eta, betaMax` 及正性；保留原 `sourceData originalRows4 originalAdmission4`、`parent6`、tagged `rho`、支撑和参数顺序。实际结论是

```text
density_norm < parent6_norm - (seed_integral + ascending14_integrals) + eta,
```

且同一 rho 同时有上筛 majorant、绝对值 ≤1、squarefree/coprime 与原 support。其完整精确类型附在文末。

`S1UpperBudgetAndRetainedEighth20261202/README.md` 和对应运行记录确认该模块 normal/kernel 成功，但完整密度根的传递源码对应仍有 34 项未闭合（8 旧源变体、17 未绑定生成证明、8 缺邻接源码对象、1 尚未绑定对象）。实际十五项非负积分比较的 23 模块源对应已通过；整个 468 模块密度根不能据此标为当前源闭合。不能用另一份“same-rho 假设”覆盖这个状态。

更早真正的 Full87 同 rho 供应者 `P1Full87ActualTaggedDensity.exists_tagged_source_gain` 也已接受：当前 verification 源 SHA `104bfe9f0bb00a526775252b62ed501aebb302c7895a75ff22033ae4d1e06be7` 与 `P1Full87ActualTaggedDensity/VALIDATION_RESULTS.json` 一致；对象 `e5cf88344f417c8858db1ecfaaa0966ea4b02177e30f9aa419d05593551977f8`。其结论右端仍是实际 ideal-sixth raw parent 减原 87 积分和。该 named route 的 compiler changedMass 已支付，不能笼统说全部 tagged 误差仍未证明；真正缺口是为当前要消费的同一原 parent/sourceData 供应足够净成本与积分、保持兼容验收来源，以及对准选定参数和 reserve。

### 7.4 对上界计数接口的边界记录

`ActualUpperCountingInputs.eventually_RealB_le_currentK_log_of_actual_density_distribution` 仍要求同一 `attachedUpperCoefficient` 的 `hdensity` 与 signed `hdistribution`，并保留 `nu,r,epsilon,cap` 和指数 gap。新 F031 不提供它们。该接口固定原 currentK；S1 的 K1 不能直接当作相同输入。本审查只记录消费边界，不推进 B/C、计数、signed PP 或 G19。

## 8. 可接受的本轮结果标签

| 层级 | 本审查确认的状态 |
|---|---|
| 原第一积分与原全尾分析 | 既有实际供应者，不能变成新假设 |
| 原完整 compact 到 Q80 mixed | 已接受条件定理，四个有限前提未解除 |
| 新字面 F031 四成本组合 | **本报告只审查策略，尚未编译**；通过后仍为条件证书实际祖先 |
| frozen 四槽和/严格可读比较 | 既有 accepted exact scalar，不是实际积分证明的替代 |
| 历史 All22/root 对应 | 固定源码与 historical receipt 匹配；本轮兼容对象导入尚未接上 |
| 具体 Lean rows、hSource/hGeometry/hNumeric/hSum | 保留上轮未解除状态；不擅自启动大表 |
| F037、F037-S1、hUpper | 未由本轮 compact/base-cost 接线闭合 |
| 新无条件叶覆盖/新完整冻结公式 | 本审查均为 0 |

本次操作只有本地 Git/文件读取、source hash、有限导入图遍历和该审查文件写入；没有 Lean 编译、远端编译队列、积分/大表运算、仓库编辑或发布。

## 附录：真实物理接收器的完整原类型

以下从固定 HEAD 的原声明直接提取，删去证明体；不是新定理或接受范围扩张。

### 原 All22 compiled density receiver

```lean
theorem compiled_density_of_component_errors
    {N : ℕ} (hN : 2 ≤ N) {w : ℝ} {small rough : Finset ℕ}
    (hsmall : ∀ d ∈ small, SmallPrimeSupportedAt w d)
    (hrough : ∀ d ∈ rough, RoughPrimeSupportedAt w d)
    (compiled raw betaMinus betaPlus : ℕ → ℝ) (M : ℝ)
    (base : Fin 4 → ℝ) (saving : Fin 22 → ℝ)
    (baseError : Fin 4 → ℝ) (savingError : Fin 22 → ℝ)
    (hb : ∀ i, base i ≤ (baseUpper i : ℝ) + baseError i)
    (hs : ∀ j, (savingLower j : ℝ) - savingError j ≤ saving j)
    (herr : (∑ i, baseError i) + (∑ j, savingError j) < (upperSlack : ℝ))
    (hminus : |reciprocalTotientDensity small betaMinus| ≤ M)
    (hplus : |reciprocalTotientDensity small betaPlus| ≤ M)
    (hraw : physicalDensitySum (smallRoughModuli small rough)
        (smallRoughRho small rough raw betaMinus betaPlus) ≤
      ((∑ i, base i) - (∑ j, saving j) + (upperReserve : ℝ)) *
        (singularSeries N / Real.log (N : ℝ)))
    (hcompiler : M * reciprocalTotientDensity rough (fun d => |compiled d - raw d|) ≤
      (upperReserve : ℝ) * (singularSeries N / Real.log (N : ℝ))) :
    physicalDensitySum (smallRoughModuli small rough)
        (smallRoughRho small rough compiled betaMinus betaPlus) *
        Real.log (N : ℝ) / singularSeries N ≤ currentK
```

### S1 original fourth retained-eighth source gain

```lean
theorem exists_original_fourth_retained_eighth_source_gain
    (nu eta betaMax : ℝ)
    (hnu : 0 < nu) (heta : 0 < eta) (hMax : 0 < betaMax) :
    ∃ r0 : ℕ, ∀ r ≥ r0, ∃ n0 : ℕ, ∀ n ≥ n0,
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℚ, 0 < (e:ℝ) → (e:ℝ) < e0 →
    ∀ chi : ℝ, 0 < chi → chi < (e:ℝ)/10 →
    ∃ q0 : ℕ, 0 < q0 ∧ ∀ q ≥ q0, ∀ omega : ℝ, omega ≤ 1/100 →
    let d := sourceData originalRows4 originalAdmission4 e q chi omega
    ∃ m : ℕ, 2 ≤ m ∧ ∃ beta : ℝ, 0 < beta ∧ beta < 1/8 ∧ beta < betaMax ∧
      nu*beta < 1/1000 ∧ nu*beta < sigma m/128 ∧
      ∃ tau0 : ℝ, 0 < tau0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ N ≥ N0, Even N → ∀ tau : ℝ, 0 < tau → tau ≤ tau0 →
        let w := (N:ℝ)^(nu*beta^2)
        let z := (N:ℝ)^(19/96:ℝ)
        let L := (N:ℝ)^(nu*beta)
        let moduli := P4AUpperTaggedBetaAttachment.support N N w z
        let Rho := rho (width r) n d m N N w z tau L
        1 < w ∧ 1 < L ∧ w ≤ z ∧ w ≤ L ∧ z ≤ (N:ℝ) ∧
        physicalDensitySum moduli Rho * Real.log (N:ℝ) / singularSeries N <
          raw (parent6 d m N false) N N 0 z * Real.log (N:ℝ) / singularSeries N -
            (cellIntegral (.remaining .seed) +
              ∑ i : Fin 14, cellIntegral (.remaining (.ascending i))) + eta ∧
        (∀ k : ℤ, actualSmallRoughIndicator N z k ≤
          physicalDivisorSum moduli Rho k.natAbs) ∧
        (∀ b : ℕ, |Rho b| ≤ 1) ∧
        (∀ b : ℕ, Rho b ≠ 0 →
          Squarefree b ∧ b.Coprime N ∧ (b:ℝ) < (N:ℝ)^(599/1000:ℝ))
```
