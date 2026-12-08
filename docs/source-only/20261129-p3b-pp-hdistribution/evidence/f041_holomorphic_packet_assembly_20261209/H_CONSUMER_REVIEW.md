# 原 S03 全纯 H 消费者及实际谱族绑定审查

基线：`7398c536b088551d4242dcf77ff7e2ffcfbae1e5`。本轮目录标识：`20261209`。范围仅为原主线 B 的消费者定位；未运行编译器、未修改生产源码、未恢复外部谱论模块。新增源码阅读 **4 / 4**，已停止扩读。上轮已审的实际 Forms、Petersson 基、Fourier 线性泛函和有限 oldspace 比较均复用既有结论。

## 1. 结论

**当前已有真实的全权重、全 Petersson 基 holomorphic spectrum 入口；上轮逐 oldspace 比较尚不能直接推出原完整 H 分量。** 两者的间隙应写成具体的实际对象绑定与完整旧空间分解/统一损失实例化，不能写成“全局全纯谱或完整基尚不存在”。

本轮新定位的当前源码链是：

1. `OriginalHolomorphicWeightSum20261112.holSpectrum` 使用 `Σ j : ℕ, BasisIndex z (j+1)` 对完整实际基求和。
2. 同命名空间的 `holomorphic_absolute` 对此 dependent full basis 证明绝对收敛；其证明实际使用 `formsBasis`、两 cusp 的 `frameR` 与既有 `basis_mass`。
3. `f041ActualBeta_signedPoissonBlock_hasSum_positiveHolomorphic` 直接消费这个 `holSpectrum`，保留原 collision 和 residual series。

然而原 `ClassicalInputs` 及已验收的 `regularPacket_of_discrete` 仍参数化于同一个 `H/k/RH`。本轮所核的直接消费者和四份新源中，没有出现将该 tuple 实例化为上面 canonical family 的完整应用声明。**这是有界未定位结果，不是全库不存在的判断。**

可做的小适配是：将原 H 的原子测度、cutoff 和 signed row 展开成同一实际 canonical full basis 的有限权重 packet 二次型，并证明负号 H 贡献为零。完成它不等于支付完整 H 比较：后者仍需同一实际 Forms 的全旧空间正交覆盖、真实旧形式/Hecke 输入以及原量词顺序下的统一损失。

## 2. 原消费者的精确 H 类型、测度和行

原消费者来源为 [P3BM001ActualMediumClassicalSpectralReturn.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-advance/pinned-imports/P3BM001ActualMediumClassicalSpectralReturn.lean)；其直接定义来源为 [P3BM001ActualSquareE2W4DrappeauSignedTrace.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-review/ImbalancedChen/P3BM001ActualSquareE2W4DrappeauSignedTrace.lean)。这些本地字节均与当前基线索引的 blob 一致。

准确命名空间为 `ImbalancedChen.Part3.M001.F041Drappeau20261203`。`Index`、`regularMeasure` 和 `row` 的定义在 `DrappeauSignedTrace`，不在 `SpectralReturn25`。

```lean
abbrev Index (z : ℕ) (M H : Type*) :=
  M ⊕ (H ⊕ (Parameters z × ℝ))

-- 原 H 原子测度，作为 regularMeasure 的第二项
Measure.sum fun v : H =>
  ENNReal.ofReal (1 / (2 * Real.pi)) •
    Measure.dirac (.inr (.inl v))

-- 原 H 行
row RM RH one (.inr (.inl v)) m =
  if 0 < m then RH one v m.toNat else 0

-- 原 cutoff 使用的 H height
regularHeight t k (.inr (.inl v)) = (k v : ℝ) - 1
```

`ClassicalInputs` 的参数是 `H : ℕ+ → Type`、`k : ∀ z, H z → ℕ`、`RH : ∀ z, Bool → H z → ℕ → ℂ`。它没有额外的 actual-basis 身份字段。其 `regularPacket` 固定使用 `one = true`，两侧分别为同一有限 `J,b` 上的

```lean
∑ n ∈ J, b n * dephase s A z n *
  signedRow z (RM z) (RH z) true v (s * (A : ℤ) * (n : ℤ))

∑ n ∈ J, b n * dephase s 1 z n *
  signedRow z (RM z) (RH z) true v (s * (n : ℤ))
```

并在同一 `spectralCut (regularHeight (t z) (k z)) V` 上积分。损失是

\[
CR\,(zA)^\delta A^{7/32},
\]

其中 `CR : ℝ≥0` 是 `ClassicalInputs` 的一个统一字段，先于所有 level、`V`、`A`、`J,b` 选取。

正号 `s=1` 且 `A,n>0` 时，H 行为 `RH true v (A*n)`。负号 `s=-1` 时，原行在两侧的每个频率都为零。因此负号 H packet 为零是直接稿内化简，不需要另一个负频率全纯谱输入。

原 trace 对 H 原子的 multiplier 是

```lean
if opposite then 0
else 2 * I ^ k v * moment (k v - 1) (spectralTest l Y₀)
```

故完整 F041 使用的同一 tuple 还必须保持这个整数权、两 cusp 行和原 trace 规范；不能只在 `regularPacket` 一处换成方便的替代 H。

## 3. `regularPacket_of_discrete` 没有自动做 H 实例化

已验收 [P3BM001ActualContinuousPacket.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-advance/accepted/src/ImbalancedChen/P3BM001ActualContinuousPacket.lean) 中的
`regularPacket_of_discrete` 具有以下关键量词：

```lean
∃ C : ℝ≥0, CR ≤ C ∧
∀ {M H : Type} [Countable M] [Countable H]
  [MeasurableSpace M] [MeasurableSingletonClass M]
  [MeasurableSpace H] [MeasurableSingletonClass H]
  (z : ℕ+) (t : M → ℝ) (k : H → ℕ)
  (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ), ...
```

它消费原 `regularSieve` 的 MemLp 部分和**原 M+H 整体离散测度**上的 packet 比较，再接已证明的实际连续分量。`regularDiscreteMeasure t` 恰是原 regularMeasure 的 Maass 原子项与上述 H 原子项之和。

因此：

- 完成纯 H 比较，只完成尚余离散输入的一部分。
- 当前 adapter 不选择 `H`，不构造 `RH`，也不识别 canonical Petersson basis 与 `H`。
- 可复用其原积分/可积性处理；不能把完整 `hDiscretePacket` 重新当作一个供应定义，从而宣称支付了 H。

## 4. 当前确实存在的 canonical full basis 入口

新增源 `Part3OriginalHolomorphicProjectionMarks.lean` 中有实际定义：

```lean
namespace ImbalancedChen.Part3.OriginalHolomorphicWeightSum20261112

def holSpectrum (z p b : ℕ) [NeZero z] (Φ : ℝ → ℂ) : ℂ :=
  ∑' j : ℕ, ∑ i, basisTerm z p b Φ j i
```

当前 `Part3OriginalHolomorphicWeightSum.lean` 对同一族给出：

```lean
theorem holomorphic_absolute (z p b : ℕ) [NeZero z]
    (hp : 0 < p) (hb : 0 < b)
    (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun t : (Σ j : ℕ, BasisIndex z (j+1)) =>
      ‖basisTerm z p b (spectralTest ell Y) t.1 t.2‖)
```

该证明的实际系数是

```lean
frameR N (NeZero.pos N) (j+1)
  (formsBasis N (j+1) i) 1 p

frameR N (NeZero.pos N) (j+1)
  (formsBasis N (j+1) i) cuspOneMatrix b
```

所以实际全纯 family 并不是自由给定的一组复数行。此入口明确落在既有真实 Petersson 空间、完整 ONB 和原两个 cusp 的 Fourier 系数上。

当前 `P3BM001ActualSquareE2W4B15PositiveHolomorphic.lean` 的
`f041ActualBeta_signedPoissonBlock_hasSum_positiveHolomorphic` 把物理正号项写成

```lean
holSpectrum q.2 n h.natAbs Φ
  + original_collision
  + ∑' d : ℕ+, modulusTerm original_residual q.2 n h d
```

这给出真实 F041 正号几何路径对 canonical holomorphic spectrum 的消费位置。它并不把 `ClassicalInputs.trace` 的全谱恒等式直接关闭，且其结论不是原 H packet 比较。

本轮另读 `P3BM001ActualSquareE2W4SpectralReturn.lean` 后确认，其
`f041ActualBeta_signedPoissonBlock_return_of_eq24` 是从仍显式保留的原 `(24)` 有界式到 `(25)` 的数值回收；它没有 H、`formsBasis` 或 `RH` 身份构造，不能充作这一绑定。

`basisTerm` 的更下层定义在该链的 import 中；本轮 4 源预算已用完，未继续展开 `Part3OriginalWeightedPetersson`。因此本报告不把尚未逐因子核验的 `basisTerm = 原 printed-row product` 宣称为已完成的等式。

## 5. 下一小适配所需的准确身份

历史已审的 [Part3PrintedHolomorphicRegularNorm.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-oldspace/refs/Part3PrintedHolomorphicRegularNorm.lean) 提供 `Atom q = Σ j, BasisIndex q (j+1)`、`printedCoeff`、原 `1/(2π)` 的 `printed_shell_eq` 与 `printed_cumulative_eq`。这是实际规范参照；它并非本轮已验证为当前原 consumer 的现成 tuple 实例。

要把本轮 canonical full basis 和原 H 消费者准确接起来，所需身份是：

| 项目 | 必须保持的实际对象/恒等式 |
|---|---|
| 全部 H 标签 | 同一 `Σ j : ℕ, BasisIndex z (j+1)`，或对原实际 H 的已证明重索引/酉基变换；不能只取某个 oldspace。 |
| 整数权 | 对 `(j,i)`，`k = 2*j+2`；因此原 height 恰为 `2*j+1`。 |
| 正 cusp-one 行 | `RH true (j,i) n` 等于 `sqrt((2*j+1)!/(4π)^(2*j+1)) * sieveCoeff z (NeZero.pos z) (j+1) (formsBasis z (j+1) i) cuspOneMatrix n`。 |
| 另一 cusp 行 | 为完整 F041 同族绑定保留原 `one=false`、`g=1` 的同规范系数；S03 的该比较自身只消费 `one=true`。 |
| H 测度 | 每个标签权重仍为 `1/(2π)`；不把它再吸收到已 printed 的系数后重复计入。 |
| cutoff | 原 `|k-1|≤V` 精确变为 `|2*j+1|≤V`，没有扩大 `V` 或改变权重族。 |
| packet | 同一 `J,b,A` 和原 `dephase`；没有 `J.card` 损失。 |

这里的行身份应由既有 `sieveCoeff`、`printedCoeffMap_apply`、原 frame 定义和实际 family 定义证明，或由真实完整基的 Parseval 重索引证明。它不应被增加为自由 `hRowsMatch` 假设。上轮新生产模块已经在 actual Forms 上完成所需 cusp-one printed 泛函的线性绑定。

得到这些身份后，原正号 H 分量可精确写成

\[
\frac1{2\pi}\sum_{j:\,|2j+1|\le V}\sum_{i\in\mathrm{BasisIndex}(z,j+1)}
\left|\sum_{n\in J}b_n\,e(-An/z)\,
 \mathrm{printedCoeff}_{z,j}(\mathrm{formsBasis}_{z,j+1}(i),An)\right|^2.
\]

每一权的基有限，且 cutoff 只保留有限多 `j`。这一适配本身无须新建无限谱收敛理论。既有 `holomorphic_absolute` 则提供原 trace 全权重求和的真实入口，作用不同。

**适合下一步的最小稿内目标**是上述原子积分等于原 finite-cutoff/full-basis 二次型，加上原负号 H 贡献为零。在本轮可见代码范围内，它还未被证明为一个接入原消费者的现成声明；本报告仅定位所需类型，不新建其替代 family 或新输入结构。

## 6. 为什么已验收 per-oldspace 供应仍不能直接关闭完整 H

已验收 [Part3ActualHolomorphicOldspacePacket.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-oldspace/accepted/src/ImbalancedChen/Part3ActualHolomorphicOldspacePacket.lean) 和 [HolomorphicOldspaceApplicationCheck.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-oldspace/accepted/src/HolomorphicOldspaceApplicationCheck.lean) 处理一个固定实际

```lean
S : Submodule ℂ (Forms N (j+1))
e : OrthonormalBasis ι ℂ S
f : τ → S
ξ : ι → τ → ℂ
e i = ∑ d, ξ i d • f d
```

并消费真实规范化 `sieveCoeff` 上的未去相位 ABL 逐频率关系。其损失为

\[
|\tau|\left(\sum_{i,d}|\xi_{i,d}|^2\right)\Lambda^2.
\]

私有应用已乘原 `1/(2π)` 并加入固定权的 `k-1` cutoff。因此该供应应直接复用，不重证有限 Cauchy/Parseval。

但要汇总到完整 H，仍需以下原登记低层经典输入的实际实例：

1. 同一 `Forms N (j+1)` 被所用实际 oldspaces 正交覆盖；每个 oldspace 的实际 normalized dilations、基展开和原 Fourier 系数对应准确。
2. 把全基 packet 能量与各 oldspace 基能量之和相等的 Parseval/正交分解应用，作用于上轮已经建立的实际线性 packet 泛函。
3. 对这些实际 `ξ`、`Λ`，证明上面的损失由**同一个** `CR*(N*A)^δ*A^(7/32)` 控制，常数先于 level、权重、cutoff 和 packet 选定。不得将权重维数或 `V` 因子藏入 `CR`。

这三点没有由上轮 fixed-oldspace 定理的参数量词自动产生。尤其不能取 `f = formsBasis` 然后假定任意 chosen Petersson ONB 的每个向量都满足相同的逐行 Hecke 本征关系。那会绕过实际 oldform/Hecke 绑定。

完成 H 后，还需要原 Maass 部分，才能向 `regularPacket_of_discrete` 提供它消费的 M+H 输入，再由连续供应得到原 `ClassicalInputs.regularPacket`。完整 F041、其他原八字段以及上游 signed tail 均未在本次审查中新增关闭。

## 7. 有界来源与字节身份

当前索引为 [current-source-index.json](sandbox:/workspace/scratch/acc6aae0afc9/b-next/current-source-index.json)。新增四源均由该固定 HEAD 获取 UTF-8 内容，并计算 Git blob SHA-1，与索引 **4 / 4 相等**。新源仅驻本轮工具返回内容，未另写生产或恢复目录。

| 新源 | Git blob | 源 SHA-256 |
|---|---|---|
| [P3BM001ActualSquareE2W4B15PositiveHolomorphic.lean](https://github.com/UyNewNas/goldbach-formalization/blob/7398c536b088551d4242dcf77ff7e2ffcfbae1e5/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualSquareE2W4B15PositiveHolomorphic.lean) | `2ea46d54f47ef8e3eb9b90eb1dc54028d7b9a595` | `2462bfdf4557b5851b27aadcc2f388398e24792ef369a311ce4fe4420393aebf` |
| [P3BM001ActualSquareE2W4SpectralReturn.lean](https://github.com/UyNewNas/goldbach-formalization/blob/7398c536b088551d4242dcf77ff7e2ffcfbae1e5/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualSquareE2W4SpectralReturn.lean) | `8ff7088fb659851e3a5ac088ccd7d0c28b436f88` | `d512c2fc47ecb87144ef3b66fc125ff6f5851cd119386e88fb7fe1a71a601aa1` |
| [Part3OriginalHolomorphicWeightSum.lean](https://github.com/UyNewNas/goldbach-formalization/blob/7398c536b088551d4242dcf77ff7e2ffcfbae1e5/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3OriginalHolomorphicWeightSum.lean) | `dd7f9b18027f53db3be1ccbed76398f29cce0f31` | `cc225f576595ad11d2a56e55b2ac32ed81dd077e0c4eb19e42e50856c38c8fc4` |
| [Part3OriginalHolomorphicProjectionMarks.lean](https://github.com/UyNewNas/goldbach-formalization/blob/7398c536b088551d4242dcf77ff7e2ffcfbae1e5/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3OriginalHolomorphicProjectionMarks.lean) | `64db5dd87e613bbc73070dc8def4c9fc01b6247a` | `1b470a976e84eee77bf2c5ee232c9b2bd6a7cd25f60bb160ef1700c4cb5cfb37` |

复用本地消费者/供应身份：

| 复用对象 | Git blob | 身份说明 |
|---|---|---|
| `P3BM001ActualMediumClassicalSpectralReturn` | `3176576378d6e4c145794a96984889b78229c589` | 本地字节 = 当前索引。 |
| `P3BM001ActualSquareE2W4DrappeauSignedTrace` | `fcd1b015e6ca2bfed6361dead6adca27e8a36ced` | 本地字节 = 当前索引。 |
| `P3BM001ActualContinuousPacket` | `0755680b8de97df99b65d2ad2ca58ecff4079dce` | 既有验收源码字节 = 当前索引。 |
| `Part3ActualHolomorphicOldspacePacket` | `12293a894f7713c1528b33852ade4a2886a990e7` | 上轮验收源码字节 = 当前索引。 |
| `HolomorphicOldspaceApplicationCheck` | `616fd4543cd5fb83248527f462188feb8ccc1f1a` | 私有验收应用；SHA-256 `b59bc434805de8828b0902c4444767f752d782017c8e89c49786e2dfd2407f43`。 |
| `Part3PrintedHolomorphicRegularNorm` | `cdefdca0c1a495905da8dfa4905a9f3649ab1fe3` | 历史 HEAD `fa22a56829ee880404516a36d498ce27dcb32f92` 的既审参照，不冒充当前 production import。 |

本轮新增 Lean 证明、生产修改、编译和内核验收均为 **0**。该结论仅说明已定位的真实入口、可做的小适配和准确剩余边界，不改变原任务范围或完成状态。
