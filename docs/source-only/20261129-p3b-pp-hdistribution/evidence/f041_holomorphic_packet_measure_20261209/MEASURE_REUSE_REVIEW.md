# 原 H 原子测度、有限原 cutoff 与全权 packet：有界复用审查

基线：`664bea4ff50795021dd9a25bc450833a406ba07b`。
范围：主线 B，原 canonical 全纯分量；原符号、cusp-one 相位、权重与
高度 cutoff 保留。**审查与私有候选已完成，候选尚未编译验收。**

## 1. 源身份和本轮读取边界

本轮当前索引为
[current-source-index.json](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/current-source-index.json)，
标明上述 HEAD、生产前缀
`docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen`、tree
`6d53067db786c8afe24fedf111d5869f22ac5d08`，共 903 项。该索引本地 SHA256
为 `a9d9750c6724ab262c55452f6ea59ec947415b2c9d0b9fd6cf7b25485c6df882`。

| 指定复用源 | 当前身份 | 本地内容绑定与用途 |
| --- | --- | --- |
| `P3BM001ActualContinuousPacket.lean` | 当前索引 blob `0755680b8de97df99b65d2ad2ca58ecff4079dce` | accepted 文件 Git blob 相同，SHA256 `3ae6b0ba0459e11697cdf0fe311bff0a383d1dc5ab51d8e8c2c7ac0ccc331edb`；复用原 measure／cutoff／indicator／积分技术。 |
| `Part3PrintedHolomorphicRegularNorm.lean` | **不在本轮生产索引** | refs 文件 blob `cdefdca0c1a495905da8dfa4905a9f3649ab1fe3`，SHA256 `f1f80826c235403b56649a2a277e7ff9798e6d5916f9db5bc07ac80f27b6ef15`；只作历史公式核对，不作为当前可导入供应者。 |

实际读取位置：

- [原 continuous packet accepted 源](sandbox:/workspace/scratch/acc6aae0afc9/b-advance/accepted/src/ImbalancedChen/P3BM001ActualContinuousPacket.lean)
- [历史 PrintedHolomorphicRegularNorm refs](sandbox:/workspace/scratch/acc6aae0afc9/b-oldspace/refs/Part3PrintedHolomorphicRegularNorm.lean)

本代理未新增读取其他当前工程模块。原 `H`、`row` 和 frame 身份由同轮
独立身份审查核对；没有重复读取其三个新源。候选实现另读取协调者提供的
[BaseDefs.lean.part](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/BaseDefs.lean.part)
与实测 [API_PROBE.txt](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/API_PROBE.txt)。
本代理未发起远端读取、编译或生产编辑。

## 2. 旧证明可以复用的准确部分

当前 continuous packet 的 `regularDiscreteMeasure` 已保留原两种离散
谱权，其中全纯部分字面为

```lean
Measure.sum fun v : H =>
  ENNReal.ofReal (1 / (2 * Real.pi)) • Measure.dirac (.inr (.inl v))
```

其 `continuous_sum_integral` 使用现成 `integral_sum_measure`、
`tsum_fintype` 和有限积分求和；`regularPacket_integral_combine` 已使用
原 `regularHeight` 的可测性、`measurableSet_spectralCut`、
`integrable_indicator_iff` 和 `integral_indicator`。本轮沿用这一套原
积分表示，不另建 norm／measure 框架。

历史 PrintedNorm 的 `Atom = Σ j, BasisIndex N (j+1)` 和有限 sigma carrier
提供直观核对；但 `finite_cumulative` 只控制给定有限 `Finset Atom` 上的
`heightCut` 能量，**没有证明原 `Measure.sum/dirac` 积分恒等式**。
`printed_cumulative_eq` 也只是有限 weight sum 与 native shell 的转换。
因此它们不能直接支付本目标，更不能把旧有限筛界当作原 H 已绑定的证明。

本轮不恢复其 `OriginalRegularThreeMeasures`、旧 `weights` 或 general
regular-sieve 依赖链。直接使用 printed 行时，不需要引入历史
`2 * shell`、Gamma 或 `holWeight` 归一化转换。

## 3. 固定的原实际对象

协调者的 BaseDefs 保持如下字面对象：

```lean
HolomorphicIndex N := Σ j : ℕ, BasisIndex N (j + 1)
holomorphicWeight N p := 2 * p.1 + 2
holomorphicMeasure N := Measure.sum fun p : HolomorphicIndex N =>
  ENNReal.ofReal (1 / (2 * Real.pi)) • Measure.dirac (.inr (.inl p))
```

这就是原 `Index N M H` 中的 H 原子分量；没有更换原谱族。每个权下仍使用
既有完整 `formsBasis N (j+1)`。printed 行由该实际向量的 `sieveCoeff`
与现有 `originalFrame` 定义，`one=true` 分支直接接上一轮的
`printedCoeffMap` / `packetMap`，不允许自由 `hRowsMatch`。

该原子上原高度是

\[
(k(p):\mathbb R)-1=(2j+2)-1.
\]

所以原 `spectralCut (regularHeight t (holomorphicWeight N)) V` 在 H 上
正是字面条件

\[
\left|(2(j:\mathbb R)+2)-1\right|\le V.
\]

环境中的 Maass 类型 `M`、`t` 和连续分量保持原类型；本轮仅在 H 原子
measure 上积分，不对它们新增分析要求。

## 4. 有限 cutoff：只找 carrier，不更改 cutoff

私有定义采用

```lean
private def holomorphicWeights (V : ℝ) : Finset ℕ :=
  (Finset.range (⌈V⌉₊ + 1)).filter
    (fun j => |(2 * (j : ℝ) + 2) - 1| ≤ V)
```

对任何满足原条件的 `j`，由 `le_abs_self` 和 `0≤j` 得 `j≤V`；实测
`Nat.le_ceil V` 给 `V≤(⌈V⌉₊:ℝ)`，故 `j<⌈V⌉₊+1`。因此

```lean
j ∈ holomorphicWeights V ↔ |(2 * (j : ℝ) + 2) - 1| ≤ V
```

没有遗漏任何原 cutoff 中的权，也没有通过舍入增大积分区域。最终 carrier
为局部定义

```lean
T := (holomorphicWeights V).sigma
  (fun j => (Finset.univ : Finset (BasisIndex N (j + 1))))
```

该 carrier 包含每个保留权的完整基。它只用于把原无限索引上的有限支持
表达式改成有限和，不产生 `card T`、`card J` 或额外 `V` 因子。
私有恒等式可处理任意实 `V`；原公开消费者仍可保留原 `1≤V` 前提。

## 5. 已确认的最短 Mathlib 路线

协调者在固定工具链和父缓存上实测的 API 记录在 `API_PROBE.txt`。
其中：

```lean
integral_sum_dirac (hneTop : ∀ i, c i ≠ ⊤) :
  (∫ x, f x ∂Measure.sum (fun i => c i • Measure.dirac (x i))) =
    ∑' i, (c i).toReal • f (x i)

integrable_sum_dirac (hneTop : ∀ i, c i ≠ ⊤)
    (hsum : Summable (fun i => (c i).toReal * ‖f (x i)‖)) :
  Integrable f (Measure.sum (fun i => c i • Measure.dirac (x i)))
```

所有 `f,x,c` 参数隐式。前者使用目标空间 `ℝ` 的有限维实例；后者直接
接受 `hneTop` 和 `hsum` 两个证明，不是 iff。此处 `c` 恒为
`ENNReal.ofReal (1/(2*pi))`，`ofReal_ne_top` 正好支付其唯一权值条件。

原 cut 记为 `C`，设 `F₀ := C.indicator F`。原高度可测性按照 accepted
continuous packet 的同一 `sumElim` 证明得到，从而有 `hC : MeasurableSet C`。
有限 carrier 的准确 membership 证明给出

```lean
p ∉ T → F₀ (.inr (.inl p)) = 0
p ∈ T → F₀ (.inr (.inl p)) = F (.inr (.inl p))
```

由此，`(c.toReal * ‖F₀ (.inr (.inl p))‖)` 的 support 被 `T` 包含。
候选用 `summable_of_hasFiniteSupport` 得到 `hsum`，再调用实测
`integrable_sum_dirac`。最后通过 `integrable_indicator_iff hC`，实际证明
`F` 对原 restricted H measure 可积。

**积分等式不靠 Bochner 积分在不可积函数上的默认值。** 候选先支付上述
可积性，再执行：

1. `integral_indicator hC`：原 restricted integral 转为 `F₀` 的全 measure 积分。
2. `integral_sum_dirac`：按原全 H 原子族展开。
3. `tsum_eq_sum`：用 `p∉T` 时为零的证明精确缩到 `T`。
4. `ENNReal.toReal_ofReal`：保持实权 `1/(2*pi)`。
5. `Finset.sum_sigma`：改成每个保留权的完整基和。

`Measure.restrict_sum` 的名字虽已实测，`Measure.restrict_dirac` 未定位。
最终候选不使用后者，也不需要先证明一般 restriction-dirac 框架。
相较先建立 measure 等式，再分别处理每个 Dirac 的路线，这个原 indicator
加 sum-dirac 方案只需要一次当前实际积分展开。

## 6. 已写的必要私有 helper

[MeasureLemmas.lean.part](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/MeasureLemmas.lean.part)
接在协调者 BaseDefs 后，沿用命名空间
`ImbalancedChen.Part3.M001.F041Drappeau20261203`。它仅定义私有
`holomorphicWeights` 和私有 `holomorphic_cut_integral`。

`holomorphic_cut_integral` 的结论为

```lean
Integrable F ((holomorphicMeasure N).restrict
    (spectralCut (regularHeight t (holomorphicWeight N)) V)) ∧
  (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
    F v ∂holomorphicMeasure N) =
    (1 / (2 * Real.pi)) * ∑ j ∈ holomorphicWeights V,
      ∑ i : BasisIndex N (j + 1), F (.inr (.inl ⟨j, i⟩))
```

参数只有实际 `N`、原环境 `M,t`、`V` 和被积函数 `F`；没有可积性、能量
相等或谱收敛假设。`F` 稍后取原同系数、同去相位、同 signedRow packet
的平方范数，便同时支付比较两边所需的局部可积性。

## 7. 正负号与已验收比较的消费

### 正号

在每个 H 原子上，原 `row` 的正整数分支回到 `holomorphicRow true`。
由 `originalFrame true = cuspOneMatrix` 与旧 `printedCoeffMap_apply`，
原同一个有限 packet 字面等于 `packetMap N j A J b`，没有系数替换。

将 helper 对 `A` 和 `1` 两边各应用一次，在每个 `j ∈ holomorphicWeights V`
直接消费已验收的 `holomorphic_formsBasis_packet_le`。同一个

\[
C=\Xi^2 d(N)^3 d(A)^2
\]

控制所有保留权，有限求和并乘原非负 `1/(2*pi)` 后，即得原 restricted
H 积分比较。`Xi` 必须位于所有权、分解和 packet 之前；不能在每个 `j`
后分别选择常数，也不能对块常数或 weight 常数求和。

原几何、单位 dilation、展开、低层基数／系数界与全纯 Hecke／ABL 关系
仍逐权显式提供。它们不包含目标能量界；固定权比较的 proof value 必须
真实消费上一轮供应者。

### 负号

原 `row` 在 H 分支按 `if 0<m then RH ... m.toNat else 0` 定义。
因此 `s=-1`、原自然频率下，H 原子的每个 signed row 项直接为零；同一
有限和、平方范数及 H 积分都为零。无需新增“全纯负 Fourier 系数消失”
定理，更不需要无限谱论。

这里的零结论只用于 H 原子。不能把整个 `Index` 上的 signed row 断言为零，
因为原 Maass 和连续分量仍可能非零。最稳妥的实现是先用本 helper 将 H
积分化为原子有限和，再逐项化简原 H 分支。

## 8. 真实增量与停止边界

本轮可以支付的稿内步骤是：**原 canonical H 原子测度在原 finite-height
cutoff 上的真实积分身份、内部可积性，以及已有固定权比较的全权有限求和**。
不需要原 `regularSieve` 再提供这部分可积性，也不需要新的全权无限谱收敛。

历史 PrintedNorm 依赖链没有恢复；未新增一般 measure 工具框架、RawInput、
自由行族或 packet 能量输入。当前 candidate 未经本代理编译，所有严格编译、
独立 kernel、实际应用 type/value 与 value-only 消费路径由协调者统一验收。

原完整 H 经典数据的构造、trace 全谱绑定、Maass 分量、最终统一 CR 吸收、
其余原八字段、S03/F041、F043 signed tail、hUpper、S1 与数值覆盖继续保留。
本局部测度连接不能据此登记完整原 `hDiscretePacket` 已关闭。
