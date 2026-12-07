# C retained-rough selector：完整源码语义与范围审查

## 结论

**当前源码未发现阻止验收的数学范围问题。** 它给出了原 retained-rough selector 的具体完整模数编码，证明其在实际 t/e/d 支撑上保留原项，并将相同 selector 实际代入上轮固定 W 加权卷积。原完整模数 squarefree 限制仍在；没有以 padded W 几何替代原 rough gates，也没有把固定 atom 结果夸大为整个物理系数族的分解。

审查对象：`work3/src/ImbalancedChen/P5OriginalWRetainedRoughSelector.lean`。

只读源 SHA-256：

`d1591948902466b615ce56b00124f3d2c899f756a20bcfa054646c6b0f4f2d52`

父任务报告恢复核心及 W filtered consumer 在 compile2 已 exit 0，完整新增文件正在编译。本审查未调用工具链、未启动远程作业、未修改源码；不据只读审查宣称完整文件已通过 strict、kernel 或 axioms 验收。

## 1. 只有一个新的任务专用定义

`retainedRoughTest N cap w Z L H q` 检查旧 `canonicalSlots N cap w Z q` 的乘积是否属于**同一** `fixedRoughSupport (ordinaryRetainOdd L) N cap w Z`，通过时取 H(q)，否则为零。

因此 N、cap、w、Z、L、原 retention policy 和 H 的完整模数参数均被明确保留。没有新增 extractor 框架，没有把原 rough support 改写成仅满足区间或 padded cube 的集合，也没有改动已有定义。

定义注释正确注明：这个 test 单独不是完整 physical-support predicate。canonicalSlots 对非平方自由输入只保留不同素因子；源码仅在适当支撑或完整平方自由分支上使用其产品恢复结论，没有声称它全自然数上保留素数重数。

## 2. 恢复核心没有循环使用 retention

私有 `canonicalSlots_prod_of_band` 的条件只有：prefix 产品的素因子均 `≥Z`，e 的素因子均 `<w`，d 平方自由且其素因子属于原 rough universe。**它没有要求 d 已被原 retention 接受。**

证明通过完整模数的 primeFactors 分解得到 canonical 列表的 toFinset 恰好是 d.primeFactors；用原 `canonicalSlots_nodup`、`List.prod_toFinset` 与平方自由整数的 primeFactors 产品恢复 d。这保留了原 rough universe 的 cap、target exclusion、下端点包含与上端点排除。

公开 `canonicalSlots_whole_atom_product` 进一步在原 `actualPrimeSlotBox P (wholeLabels r)` 上恢复 `(ps.drop 4).prod`。它准确拆分原前四个 prefix occurrences 与原 r 个 rough occurrences；没有按算术 tuple 改组，也没有新建 greedy decision fibres。

该 theorem 只要求 `Squarefree (e * ps.prod)`，并把此性质传给 rough tail 的产品；**没有先要求 tail 被 retained**。因此它可同时处理后续 retained test 的真、假两分支，不存在用结论充当前提的循环。

## 3. 强 Z cutoff 已显式保留

`retainedRoughTest_actual_physical_product` 与 `canonicalSlots_whole_atom_product` 都显式要求：

`∀ i, Z ≤ (N : ℝ) ^ aP i`。

这正是排除 prefix 素数进入原 `[w,Z)` rough universe 的必要条件。代码没有仅凭旧 W 的 `w≤N^aP_i` 或 alphabet 不交擅自推出该强条件。

W filtered consumer 明确接收 `hwZ : w≤Z` 与强 hcut，再用 `hwZ.trans (hcut i)` 供应旧 W 所需的小因子 cutoff。实际 outerSigma consumer 则从原 row `cutoffExponent≤a_i` 与 hN 推出强 cutoff，保留同一个选中 j、boxPolicy、rowZ、rowD 与 w；没有增加新的解析前提。

## 4. 实际 outerSigma 消费者覆盖全部 q 和零系数

`actual_outerSigma_mul_retainedRoughTest` 的结论是：

```text
outerSigma q * retainedRoughTest ... H q = outerSigma q * H q
```

量化范围是任意 q、任意 H。其证明直接消费已验收的 `actual_outerSigma_eq_rank_beta_smooth_fibres`，在原 t/e/d 三重有限和内按完整乘积是否等于 q 分类。真实原支撑项用 `retainedRoughTest_actual_physical_product`，其余项为零。

没有 `outerSigma q ≠ 0`、beta 非零、smooth 因子非零、正 rough rank、或对系数除法的步骤。因此 beta=0、实际系数为0、支撑外 q 和 r=0 均没有被额外前提排除。

这个实际消费者也**没有额外要求上轮 G theorem 的 prefix hdis**。它只保留上轮原 fibre identity 的 hN、heta、hnu、heps、epsilonBudget、selected j、hsep 和原 hcut；H 与 q 是新增测试参数，不是新数学假设。

## 5. W filtered consumer 保留原系数和全局 squarefree

`W_whole_atom_retained_smooth_beta_regroup` 实际调用旧 `W_whole_atom_smooth_beta_regroup`，把 H 实例化为同一个 `retainedRoughTest`，再将左端改写成原 slot box 上的过滤和：

`(actualPrimeSlotBox P (wholeLabels r)).filter (fun ps => (ps.drop 4).prod ∈ rough)`。

保留情况如下：

| 项目 | 当前源码 |
| --- | --- |
| 原 retained support | 同一个 `fixedRoughSupport (ordinaryRetainOdd L) N cap w Z`，同时出现在 raw tail filter 和完整模数 test 中 |
| 全局 squarefree | 左端仍为 `F(e*ps.prod)`，右端仍为 `Fret(a*b*m)`；两个测试都先检查完整模数 Squarefree |
| 非 squarefree 分支 | 仅用旧 F 为零关闭；没有删除 group gamma 的非平方自由 fibres 或假设各组分别平方自由即可 |
| 分组 | 同一个旧 `groups N B eta ... A` 的 left/middle/right |
| rank sign | 原 `(-1)^r`，未改为某个 group 的长度、gamma 符号或另一 rank |
| 原 normalization | 原 `M_res = ∏_label multiplicity!`，及同三个 `actualPrimeLabelBlocksFactorial`；各出现一次 |
| beta | 同一 N/cap/w/betaLevel，按固定 r 奇偶选择 plus/minus；只附着第三组一次 |
| smooth multiplier | 同一个旧 G 和同三个 weighted gamma；未重定义 smooth 因子 |
| 一界 | 直接复用旧 W 输出，三个最终系数的绝对值一界没有加额外条件 |

重复 rough labels 仍允许，原 within-label factorial 未变。对于被原 rough support 拒绝的 raw products，左右 test 同时归零；代码没有把接受的整数集合替换成重新选择的算术盒。

W theorem 仍是具体固定 atom 的有限恒等式，L、betaLevel 等作为原参数保留；把它实例化到真实 selected row 时，仍须使用同一行的 rowD、rowZ、cap 与 common beta 参数。实际 outerSigma theorem 已使用这些真实行参数，但此文件没有因此自动完成全部 atom 家族的组装。

## 6. 本轮已关闭的局部缺口与仍未关闭的范围

本轮源码确实给出：

- 原 retention test 的完整模数函数编码；
- 真实原 t/e/d 项上的 test 保持；
- 全 q 实际 outerSigma 乘测试函数时的保持等式；
- 原 fixed W atom 中 squarefree complete product 的 rough-tail 恢复；
- 该 fixed atom 的原 tail-retention filter 与完整模数 test 的准确 regroup。

**仍没有给出整个实际 outerSigma 等于所有 fixed rank/label W atoms 之和的对应定理。** 尤其尚未在全族组装中给出原 t/e/d fibres 到固定 labels、canonical descending representatives、原 label multiplicities 的完整计数运输；该组装中物理 `d.primeFactors.card` 与各 atom 固定 r 的显式对齐也不能仅凭本文件名字视为已经完成。当前固定 atom 的 sign 确实未改，但不得把“sign 保留”扩写为“全族物理 rank 配对已证明”。

crossing prefix/order cells、rough-wall 的 whole-family coverage 与预算仍未闭合；同一实际系数上的 SW、signed PP、density/fallback，以及终端 h₁₀₁₁ 和最终下界仍未实例化。冻结稿、原公式锁与稿外输入边界没有改变，完整 F086/终端闭合数不应由本轮局部恒等式增加。

## 7. 可用于本轮汇报的准确表述

“原 retained-rough selector 已被具体编码为完整物理模数上的函数；它在全部实际 outerSigma fibres 上保持原项，并已被固定 W 加权卷积真实消费。原 upper gates、完整模数 squarefree、rank sign、within-label factorial 与共同 beta 全部保留。实际物理系数到整个 fixed-atom 家族的完整分解、全族覆盖与解析终端仍未完成。”

本审查不建议扩大证明范围或为当前文件新增其他假设。
