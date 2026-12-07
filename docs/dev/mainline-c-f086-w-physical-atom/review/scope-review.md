# C4 实际 fixed-atom normalization：最终语义与范围审查

## 结论与审查对象

**未发现阻止当前候选验收的数学语义或范围问题。** 本文件完成了一条连续且有实际消费者的有限系数连接：原 rough word 的精确 `M_res` fibre 计数 → 每个固定 prefix/small factor 下的原 retained rough 整数 d 单计数 → 同一 selected row 的 literal `outerSigma` 有限和 → C3 原 retained smooth W 三组卷积。

审查文件：`work4/src/ImbalancedChen/P5OriginalWPhysicalAtomNormalization.lean`，378 行。

审查读取时 SHA-256：

```text
b2e56afc6827e8c47b7d14f534109b1f2b52feb59a4484f4321b5264e1042e54
```

父任务提供的已验收基线为 `46b9d1dc`；父任务报告 compile3 的数学证明已通过，只有 warningAsError 报一处 unused `ring`，现已删除，compile4 正在重验最终文件。已只读重新核对这一行变动：`field_simp` 之后删去 `<;> ring`，声明、假设和结论均未改变。本报告没有启动编译、远程作业或修改 Lean 源码；不把语义审查当作 strict、kernel 或 axioms 已通过的证据。

## 1. 精确原 Mres，而不是一界或替代阶乘

`rough_fine_word_squarefree_coefficient` 的结论明确为：

```text
actualPrimeTupleCoefficient (actualPrimeSlotBox actualFineSets word) d
  = ∏ i∈word.toFinset, (word.count i).factorial
```

它保留实际 `finePrimeSet N cap w Z (aR i) (bR i)`，没有换成旧 τ 网格或只保留区间的宽化集合。重复和非相邻的相同 labels 均允许；原 word 不需要额外排序前提。

证明使用已有 `actualPrimeLabelBlocks_moebius_fibre_disjoint`，`groupBlocks word` 的 word permutation、factorial 等式和 coefficient transport 仅负责接口适配。没有假设 fibre 大小，也没有把≤1直接升级为等式。

`M_res>0` 来自原 factorial 产品，μ(d) 非零来自显式 `Squarefree d`；在后续实际 consumer 中，该平方自由条件由**同一原 fixedRoughSupport** 导出。不存在新增 β 或实际系数非零条件。

四个 prefix occurrences 完全未进入这个分母；三个后续 group factorials 也没有混入此 fibre 计数。后续 theorem 中原 residual M 与原各组 factorials 的位置均沿用 C3。

## 2. μ 只作用于 rough d；rank 与 beta 同源

关键调用明确是：

```lean
actualPrimeLabelBlocks_moebius_fibre_disjoint Q blocks 1 d ...
```

因此 cancellation 使用的是 μ(d)。没有把 μ(e·prefix·d) 误当成 rough sign，也没有额外引入 μ(e) 后遗漏其消去。

私有 `rough_product_rank` 从该**同一**实际 rough word 的 product-image 成员 d 和 `Squarefree d` 推出 `d.primeFactors.card=r`。它以实际 prime entries、unique factorization、primeFactorsList 的长度和原 word 长度为依据；rank 不是 caller 提供的替代值。

`retained_whole_slots_eq_physical_atom` 在每个原 retained d 分支同时用这个 rank 等式改写：

- 原 `(-1)^r`；
- 原 `if Even r then plus else minus`。

所以物理左／右两种写法使用同一个 d-rank，不存在 sign 由一个 rank 决定、β 却由另一个 rank 决定的问题。原 sign 和 β 各出现一次。

## 3. 原 retained d 的单计数与全部支撑条件

`retained_whole_slots_eq_physical_atom` 的左端是 C3 同一全 Cartesian word、同一 `(ps.drop 4).prod∈rough` filter；右端是：

```text
∑ e∈small, ∑ ts∈TP, ∑ d∈rough.filter (fun d => d∈DR), ...
```

其中 DR 是同一实际 rough label word 的原 product image。通过既有 `actualPrimeTuple_sum_by_product` 聚合 raw fibres，再用精确 Mres 消去原 normalization，故**每个固定 e、ts 下，每个 retained d 恰计一次**。此结论不涉及不同 atoms 之间的重复计数。

`slotBox_sum_append` 精确拆开前四个原 occurrences 和 rough tail；`ts.length=4` 被用于证明 drop 4 真正是该 tail，未将一个算术 decision fibre 视为 Cartesian box。

同一 N、cap、w、Z、L 保留在 small、rough、实际 fine prime sets 和完整模数 test 中。rough labels 的 disjointness 是旧 W `labelSet` 的 hdis 经 `4+i` 编号投影，没有新加 fibre-uniqueness 假设。

G 的参数、cell、inner/delta/fine 与 C3 一致。small 因子 e 的 G 值用已有 `smoothWeight_small` 在原 cutoff 下证明为1，从而把 G 正确改写成完整物理模数上的值。

## 4. 完整 Squarefree 仍在原测试位置

两个相关测试完整保留：

```text
F(m)    = if Squarefree m then H m else 0
Fret(m) = if Squarefree m then retainedRoughTest ... H m else 0
```

generic normalization 保留 `F(ts.prod*(e*d))`。实际主消费者仍保留同一个 F，W RHS 仍保留同一个 Fret。这里既没有把完整平方自由替换为“各组分别平方自由”，也没有删除原 raw gamma 的非平方自由 fibres。

完整模数重排仅用乘法交换结合律，例如 `e*(ts.prod*d)=ts.prod*(e*d)`；Sf 与 H 都在同一个重排后的整数上。没有移除 H 或把它改为只依赖 rough d 的解析 test。

## 5. literal selected-row outerSigma 被实际消费

主 theorem `actual_outerSigma_fixed_atom_W` 左端直接出现已有：

```text
outerSigma n eta j N w (nu*epsilon) aP bP inner delta fine cell
  (ts.prod*(e*d))
```

并非新定义的“物理系数”替代物。对每个 `ts∈TP`，私有 `prefix_list_realization` 给出 `ts=List.ofFn t`，且该 t 属于原 `actualPrimeBoxTuples N aP bP`。随后实际调用：

- `actual_outerSigma_eq_rank_beta_smooth`；
- `smoothWeight_actual_physical_product`；
- `prefixPrimeSet_disjoint_of_alphabet`；
- C3 `W_whole_atom_retained_smooth_beta_regroup`。

由此原 σ 值、物理 d-rank、同一 common β、四个原 smooth factors 及 W 使用的 G 真正接在同一证明链上。

### 同一 selected row 的参数核对

| 参数 | 当前主 theorem |
| --- | --- |
| 原 selected cell | 同一个 `j : Grid n` 与 `hj∈selectedCells n` |
| W 的 B | `gridBox n j`，htrace 和 groups 一致 |
| policy | `boxPolicy (gridBox n j)` |
| Z | 同一 policy、box、eta、N 的 `rowZ` |
| L | 同一 policy、box、eta、N 的 `rowD` |
| cap | `Nat.ceil Z` |
| w | `N^(nu*epsilon^2)` |
| betaLevel | `N^(nu*epsilon)`；与 outerSigma 的 `nu*epsilon` 参数配对 |
| prefix box | 同一 aP/bP；同一 hsep 与原 row cutoffExponent 条件 |
| smooth factors | 同一 inner、delta、fine、cell |
| W assignment | 同一 A、labels、bP 与 bR；htrace 未改变 |

`w≤Z` 由旧实际 selected-cell common-parameters theorem 提供。强 prefix cutoff `Z≤N^aP_i` 由原 row cutoffExponent 与 hN 推出，没有仅用较弱的 small-prime cutoff 代替。

原 hN、heta、hnu、heps、epsilonBudget、selected j、hsep、hcut 完整保留。hdis 与 htrace 仍是该 fixed W atom 的显式供应，没有宣称所有 labels 自动满足它们。没有新增 coefficient 非零、β 非零、正 rank 或额外 sorted labels 条件。

## 6. 复用与工程成本，不记作新组合数学

最终文件只直接 import 前轮 `P5OriginalWRetainedRoughSelector`，沿其现有依赖图复用精确 disjoint-label μ fibre theorem。

父任务选择对旧 normalized W 模块的 private `groupBlocks` 证明模式做局部适配，避免为了暴露这些接口而引入额外迁移缓存／兼容绑定对象。这一选择在源码中表现为局部 count/permutation、factorial 和 raw-coefficient transport 证明；没有改变 groupBlocks 的定义，没有调用 Lean private 内部名，也没有增设新公共 combinatorial framework。

因此验收记录可以说明存在实际接口适配和恢复证据的成本，但**不应把已有的 within-label factorial 计数、unique factorization 或 block permutation 基础重新记作新增数学成果**。本轮数学连接的新增内容是这些既有供应者在原 actual retained d 与 literal outerSigma 固定 atom 上的具体组合消费。

## 7. 本轮准确进展与仍开放范围

可以准确汇报：

“一个固定 W rough-label atom 的原 Cartesian fibre 已按原 Mres 精确规范为实际 retained rough 整数的一次计数；该有限和已逐项绑定同一 selected-row outerSigma，并接到原完整模数 retained selector 的 smooth W 三组卷积。原 rank sign、共同 β、四 smooth、各组 normalization 与完整 Sf 全部保持。”

源码顶部及主 theorem 注释正确注明：**尚未证明整个 rank/label atom family 的覆盖**。此外，当前没有给出：

- 全部原 canonical rough lists 到当前实际 finite label family 的唯一分配与覆盖；
- 不同 label words／atoms 之间的去重或相应完整计数运输；
- 全族 crossing/order/rough-wall 的覆盖与预算；
- 同一实际系数上的 SW、signed PP、density/fallback；
- 解析终端 h₁₀₁₁ 或最终下界。

本轮 fixed-atom normalization 不增加完整 F086 或终端闭合数。无须为当前候选扩大证明范围。
