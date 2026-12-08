# 主线 C：C11 同一实际 W 系数的复用审计

审计基点：`UyNewNas/goldbach-formalization@b7044b14ba9b7fbe6bfa2d576e5142aa10b3bb4a`，分支 `codex/mainline-c-f072-20261201`。只读审查现有 GitHub 源码、归档 checkpoint 与本地 C8/C10 证据；本审计没有调用编译器、启动远端任务、修改已有 proof、推送或发布。`rough-support-snippet.lean` 是按 root 指示补充的**未编译局部草稿**，不能计为已验收证明。

## 本轮唯一可推进的缺口

C10 已为原 W 行、原 mesh、全 rank 原 atom 族固定总绝对标量范数。原 W 的 whole-box medium 四个数值门槛也已有历史已编译供应者。本次不应再次证明门槛或新增“若有解析估计则有限求和有界”的包装。

root 选定的最小新目标是：把 C10 中**实际加权** `gamma1`、`gamma2`、`rho3` 的非零支持接到旧 `betaEndpointFactors`。在查阅的直接系数定义、归一化、卷积和支持源中没有找到这一字面匹配的已证明结论；需要补上有限支撑的连接，使用已存在的组合和算术事实。GitHub 精确代码检索 `actualPrimeTupleCoefficient` 加 `eq_zero` 返回 0，但该检索使用默认索引，不能单独当作当前 HEAD 全库不存在证明。

必须保持 C10 中的以下定义：

```lean
G := smoothWeight N aP bP inner deltaSmooth fine cell
gamma1 q := G q * gamma Q g1 q
gamma2 q := G q * gamma Q g2 q
gamma3 q := G q * gamma Q g3 q
small := actualSmallRosserSupport N cap w
beta e := if Even r then actualSmallRosserPlus N cap w betaLevel e
          else actualSmallRosserMinus N cap w betaLevel e
rho3 := smallRoughRho small R3 gamma3 beta beta
```

由加权系数非零得到裸 `gamma` 非零即可；不需要对 `G` 新设界或性质。`small` 是小素数乘积的全部除数，**并不**保证每个 `e ∈ small` 都小于 `betaLevel`。第三组上界必须使用实际 beta 非零的 active 定理。

## 精确可复用声明

| 当前需要 | 现成声明或定义 | 适用范围与注意点 |
|---|---|---|
| 原 W whole-box 三组端点及四个严格门槛 | `OriginalWWholeAtomMediumGates.betaEndpointFactors`、`exists_actual_W_whole_box_medium_threshold` | 已有历史 strict/kernel/restore 证据；不能因文件只在 source-only 归档中而误判没有证明。 |
| 原 occurrence word 和按 label 重排后的 coefficient 相同 | `OriginalWWholeAtomNormalized` 的 private `occurrence_set_eq`、`slotBox_map`、`groupBlocks_word`、`raw_coefficient_perm` | 可按原模块 `open private ... from ...` 复用；这些等式不需要 `hdis`。 |
| tuple 产品的自然数上界 | `actualPrimeSlotBox_prod_le_upper` | 上界参数是 `ι → ℕ`。实数端点可取 `Nat.floor` 后用现成乘积单调性转换。不能把该定理误写成直接接受实数端点。 |
| raw 非零给实际 tuple | `actualPrimeTupleCoefficient T q := (T.filter (fun ps => ps.prod = q)).card` | 定义全文无额外 support-eq-zero 公共声明。有限集非空/空集即可完成小步连接，毋须重证 factorial 界。 |
| 原 normalized gamma | `ActualNormalizedPrimeLabelCoefficient.gamma` | raw coefficient 除以 `actualPrimeLabelBlocksFactorial`。原 `actual_group_gamma` 同时输出一界和 raw 恢复式，但带 `hdis`；仅作支持连接时应复用上述无 `hdis` 的 private 等式。 |
| 正负实际 beta 的有效支撑 | `actualSmallRosserPlus_active`、`actualSmallRosserMinus_active` | 非零给 `e ∈ small ∧ (e:ℝ) < betaLevel ∧ SmallPrimeSupportedAt w e`。最后一项的 `.1` 是 `e ≠ 0`。 |
| 实际第三组卷积 | `smallRoughRho`、`smallRoughPairCoefficient`、`signAttachedCoefficient` | 当 beta 两端相同时，pair coefficient 简化为 `gamma3 d * beta e`。从有限 fibre sum 非零取非零项，不需要唯一分解、`hcut` 或 `hdis`。 |
| 第三组在 carrier 外消失 | `smallRoughRho_eq_zero_of_not_mem` | 只给零支撑；不自动给 `betaLevel` 上界。 |
| 已有 dyadic 基础 | `UniqueHalfOpenDyadicFactors.numeric_downward`、`piece_support`、`reconstruct` | 几何审计已定位。当前只补有效支撑时，不新建 dyadic 框架。 |

旧 `ActualFrozenSlotCoefficientRegrouping.actualFrozenSelectedPair_group_support` 是另一个 selected-pair allocator 的支撑结论；不能直接替代当前 W computed groups。可复用它使用的 `actualPrimeSlotBox_prod_le_upper`，不应移换分组对象。

### Beta active 的完整类型

```lean
theorem actualSmallRosserPlus_active {N cap d : ℕ} {w L : ℝ}
    (hd : actualSmallRosserPlus N cap w L d ≠ 0) :
    d ∈ actualSmallRosserSupport N cap w ∧
      (d : ℝ) < L ∧ SmallPrimeSupportedAt w d

theorem actualSmallRosserMinus_active {N cap d : ℕ} {w L : ℝ}
    (hd : actualSmallRosserMinus N cap w L d ≠ 0) :
    d ∈ actualSmallRosserSupport N cap w ∧
      (d : ℝ) < L ∧ SmallPrimeSupportedAt w d
```

### Rho3 草稿的边界

`work11/rough-support-snippet.lean` 中的 private `actual_W_rho3_support_of_group_support` 原样保留当前 W groups 的 right word、实际 `R3`、labelSet/groupBlocks/gamma、`smoothWeight`、common beta 与其 parity 选择。它把同一裸第三组的局部

```lean
gamma Q g3 q ≠ 0 → 0 < q ∧ (q : ℝ) ≤ rightUpper
```

输送为实际加权卷积的

```lean
rho3 q ≠ 0 → 0 < q ∧ (q : ℝ) ≤ betaLevel * rightUpper
```

证明取原有限 product fibre 中一个非零项，推出 `gamma Q g3 d ≠ 0`、`beta e ≠ 0`、`e*d=q`。Beta active 给 `0<e` 与 `e<betaLevel`；裸 gamma 的已证明支持给 `0<d` 与 `d≤rightUpper`。`betaLevel≥0` 从 active 自动推出，无需新假设。

局部 `hgamma3` 只能在主定理内由原 slot 端点证明后消去，不能成为新的 caller 假设。此草稿没有编译，尚未验收；最后修改 SHA256 为 `56d4f0771447ddb96d605939efb6b309dce147fed0f53371cfb7fe22bb644e36`。

## 旧 medium 供应者：确实已有编译证据

精确 donor 源码已由 root 放在 `work11/runtime-sources/P5OriginalWWholeAtomMediumGates.lean`。Git 路径为：

`docs/source-only/20261207-f086-w16-whole-atom-medium/src/ImbalancedChen/P5OriginalWWholeAtomMediumGates.lean`

其 `betaEndpointFactors N B eta u v A ell` 为 W computed groups 上

```lean
(wp w out.left, wp w out.middle, (N : ℝ)^ell * wp w out.right)
```

`exists_actual_W_whole_box_medium_threshold` 在 N 之前选 threshold，并覆盖选定原 W 行、原 chart/HB U 范围、padded prefix endpoint、非负且反序 rough endpoint、roughWidth 和原严格 even-cube 条件，输出各端点 ≥1 及原 `NumericGates` 四条件。其几何前提仍须由实际 atom 提供；现有定理不等于给任意未约束 atom 无条件四门槛。

`work11/reuse-sources/20261207-f086-w16-whole-atom-medium-checkpoint.json` 记录：

| 证据 | 值 |
|---|---|
| 原 source commit | `b0638b09a1f2d740f54c56971ea60f2f2575da8b` |
| source Git blob | `cba9d1c46486480594227d17a62858ce3c597bbe` |
| source SHA256 | `56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2` |
| olean SHA256 | `0ea6b3a7eb0b264c9290b8afa739e24d83cef057a7bfbfc5a099514308cb3add` |
| compile task | `ffd87034493545e587a8497526fa550f`，exit 0，strict/kernel PASS |
| axiom audit | `propext`、`Classical.choice`、`Quot.sound` |
| restore task | `56325dc04d154cab9f5e5be18b6866e4`，kernel exit 0 |
| 原状态限定 | `ISOLATED_LOCAL_STRICT_AND_KERNEL_PASS_RESTORE_PASS_NOT_PRODUCTION_ROOT_ACCEPTED` |

本审计的本地 SHA256 和 Git blob 计算与该 source 记录一致。此处报告历史编译证据，未重新启动编译、重新认证完整 transitive DAG，也不把历史 checkpoint 的未闭合事项全部视为今日仍未完成。

## 仍不能越过的解析与 coverage 边界

C10 的测试仍为

```lean
Fret q := if Squarefree q then retainedRoughTest N cap w Z L H q else 0
```

`OriginalWRetainedRoughSelector.retainedRoughTest_actual_physical_product` 需要原 retained rough support 成员资格。`canonicalSlots_whole_atom_product` 恢复实际 rough-tail product，但没有保证所有 outer cell tuple 都被原 retention 接受。`actual_outerSigma_mul_retainedRoughTest` 是原物理系数的精确选择器恒等式，不说明任意 regroup 后的完整 tensor 可删除该选择器。

`PresievedRoughGateMeshReserve.innerCells` 要求整格包含于 roughRegion；`outerCells` 只要求相交。`crossing_cell_wall` 将 crossing cell 点定位到几何 strip。已读直接源码里未发现同一实际 W 全族的 selector-free inner-cell analytic tensor 加算术 wall 预算供应者。纯几何定位不能替代边界权重估计。全局 squarefree 限制也仍留在 physical coefficient 与 density 中；原稿只在 analytic tensor expansion 中配套 collision 误差去除。

现有 `Part3DistributionTargets.MediumAdmissible` 不仅有四个 size gates，还含 U/V 与 scale/residue 条件、alpha 的原 rough support 和一界、beta 的 divisor bound、各 gamma 对 residue 的 coprimality。`UniformAuxiliarySW` 的常数与 threshold 在 family index、auxiliary factor、modulus、residue 之前。`RestrictedMediumTarget` 和 `RestrictedMediumObligation` 是这些未闭合分布目标的 Prop 定义，不是可凭定义调用的已证明 estimate。

`RoughPrimeUniverse.mem_roughPrimeFinset` 已保留共同 N 排除：

```lean
p < cap ∧ p.Prime ∧ ¬p ∣ N ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z
```

`actualSmallRosserSupport_coprime_target` 则直接给小因子与 N 互素。这些是以后同系数 coprimality 连接的真实算术来源；本轮 root 已锁定有效支撑，不应顺带扩写整套 `MediumAdmissible` 或 SW/PP。

`P5ZU11LoweredSignedPP.eventually_reduced_parent_upper_actualPP` 仍将 actualSignedPP 留在右端；不能声称它已经估计 PP，而且其 selected ordinary family 不能自行换成当前 W outerSigma。`P5OriginalFixedDensitySupplierAssembly` 与最终 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 仍要真实的 h1011 输入，不能用重新命名的包装代替供应。

## 关键源码身份

以下为本次读取的真实文件内容计算的 Git blob；root 须继续使用 C10 已绑定的旧 module/source/object 组合，避免把当前根目录的新同名源码误认成旧 donor。

| 本地源 | Git blob |
|---|---|
| `work11/reuse-sources/ActualFrozenSlotCoefficientRegrouping.lean` | `d353f59d377d98d9f6ba2ffe35bb4d3878aee94a` |
| `work11/reuse-sources/ActualPrimeTupleNormalization.lean` | `377c129173270f55d96da558486a6e9e98f276df` |
| `work11/reuse-sources/ActualSmallRosser.lean` | `7694cfab8b78a5df4a927ed14878935d2b4855f1` |
| `work11/reuse-sources/SmallRoughAttachment.lean` | `8eadffec1c24e742bd12906d02be91d2bb5209c4` |
| `work11/reuse-sources/SignSensitiveAttachment.lean` | `c08d5dc383ad4f789df32549b89d72c6d86146af` |
| `work11/reuse-sources/RoughPrimeUniverse.lean` | `83eed818d7e7330ddcf6bcff790a93c884a1263c` |
| `work10/old-sources/P5OriginalWWholeAtomNormalized.lean` | `1d4bc573117b9ab016b1272e08d70b521f4b7881` |
| `work10/old-sources/P5ActualNormalizedPrimeLabelCoefficient.lean` | `2e5dac5608af14e8b4da39409e5ed6dc3401edb6` |
| `work11/reuse-sources/P5OriginalWRetainedRoughSelector.lean` | `9295cae8c1c5d8289d428c86db3aa0a5c9e89c13` |
| `work11/reuse-sources/Part3DistributionTargets.lean` | `178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6` |

Retained selector 历史 checkpoint 另记录 source SHA256 `d1591948902466b615ce56b00124f3d2c899f756a20bcfa054646c6b0f4f2d52`，olean SHA256 `a31948c90b8c1fa8bf3de9b5505e70072eac07cf3a4c90704766e9403f0cca67`，strict task `bbeb54b89e0440f88c7a147e17a11b9d`、kernel task `037ebb50b3b54327b93529237849e200`、restore task `a978ab52458e4379b1815a2a45a45ff3` 均 PASS。这佐证选择器本身已有供应者，不能靠删除它来简化当前工作。

本报告新增已编译声明数为 0；新增原公式/phase/terminal 闭合数为 0。已交给 root 的最小 proof 草稿只覆盖原第三组的有效支撑运输，后续编译验收由 root 统一执行。
