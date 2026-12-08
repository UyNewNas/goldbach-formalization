# 同一 canonical H 的 printed 行与原 holomorphic trace：复用审查

> 根节点后续验收补记：本文保留有界检索阶段的判断。最终缓存边界已收敛为26个历史对象＋4个原字节恢复模块；6 strict、6新/恢复 kernel和26历史 kernel全通过。新 canonical H full-label sum与私有原应用已通过82,131声明完整闭包及18必需／5观察项实际value路径。精确当前状态以同目录 README、ROOT_CONSUMPTION、TERMINAL_DELTA 和机器回执为准。

基线：`768f10dc36e35f867126a65f79ebd53581226883`，当前 production 索引 904 项。
本轮新增当前源码读取 **2 / 4**：B15 全纯绝对可和应用、BasisMass。其余 weighted/ProjectionMarks/WeightSum 正文复用前轮已读字节，均重新匹配当前索引的 blob。已停止扩读，没有递归读取新依赖，没有生产修改或远端编译。

## 1. 结论与准入边界

**同一 canonical H 的原 trace 绑定是一个真实、有限的稿内规范化缺口；其完整标签绝对可和已有明确源声明。** 两部分必须区分：

1. 当前已接受 `holomorphicRow/holomorphicWeight/HolomorphicIndex` 与原 `regularAtom` 之间，仍需证明 printed 系数、Gamma 权重、两个 frame 的精确原子恒等式。这一步只消费既有实际 Forms 与 Fourier 规范，不需要 ABL、oldspace 或新的谱族。
2. `OriginalHolomorphicWeightSum20261112.holomorphic_absolute` 已给出**完整 sigma 标签上的范数绝对可和**，足以在原子恒等式之后支付原 `sourceTrace` 的 H 可和子句，并把 H 复数和转成同一个 `holSpectrum`。不能误用 `weighted_petersson` 的分组可和结论代替它。

机器可用性尚须单列。协调者实查接受父 overlay 缺少 `WeightedPetersson`、`ProjectionMarks`、`HolomorphicWeightSum`、B15 absolute 四个入口对象；随后在两个旧目录找到前两者的实际 `.olean`，且报告两目录中相应对象哈希相同。其精确 receipt、源码身份和工具链兼容性仍由协调者检查。`WeightSum` 与 B15 absolute 尚未找到对象，父 overlay 也缺 `BasisMass`。本审查只证明当前源码与准确声明存在，不把这些模块记为本轮新 strict/kernel PASS。

若精确旧缓存可用性核对允许只重验 `BasisMass + WeightSum` 及已明确的小范围必要项，完整 H 求和绑定仍是原目标内的可行候选；若这要求展开广泛旧谱论构建链，应在本轮停止该恢复，只支付第 1 项实际原子规范化。不能为绕过缺缓存建立第二个 `holSpectrum`、自由 `hRowsMatch` 或假定目标 H 和。

## 2. 原 `sourceTrace` 实际需要什么

定义位于当前 `ImbalancedChen.Part3.M001.F041Drappeau20261203`，源文件
`P3BM001ActualSquareE2W4DrappeauSignedTrace.lean`，当前 blob
`fcd1b015e6ca2bfed6361dead6adca27e8a36ced`。

对原 `z : ℕ+`、`m : ℤ` 且 `m ≠ 0`、`n : ℕ` 且 `0 < n`，以及原 `l : D4 → ℤ`、`Y₀>0`，定义：

```lean
let G := regularAtom (z := z) t k RM RH
  (decide (m < 0)) l Y₀ m n
```

原 H 子句（下文简称 `hHol`，不是新增结构字段）是：

```lean
Summable (fun v : H =>
  (1 / (2 * Real.pi)) * ‖G (.inr (.inl v))‖)
```

同一 `sourceTrace` 最后一项几何恒等式中的 H 贡献是：

```lean
∑' v : H,
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))
```

这里的 `m` 是任意非零物理整数 mark，不仅是 `±1`；不应把上轮 packet 的 `A,J,b`、互素条件或 `s=±1` 专用接口带进本子句。

原原子定义为：

```lean
regularAtom ... opposite l Y₀ m n v =
  multiplier t k opposite l Y₀ v *
    row RM RH true v m * conj (row RM RH false v (n : ℤ))
```

在 H 标签上，`multiplier` 为
`if opposite then 0 else 2 * I ^ k v * moment (k v - 1) (spectralTest l Y₀)`；
`row` 在非正整数频率为零。

**本原子没有 packet 的 `dephase` 因子。** 不能把上轮 S03 中的 `e(-An/N)` 再乘进 trace 恒等式。

既有 `sourceTrace_of_classical_bounds`（当前 `TraceConvergence` blob
`ec64fcc88fabcd6b87afb7bbc964206c1ed6afa0`）已经从原 `hTest/hSieve` 支付三个收敛子句，但最后原全谱几何等式仍是显式 `hTrace`。本轮 canonical H 绑定不会自动支付 Maass、连续／异常项或该全谱几何等式。

## 3. canonical H 与两个物理符号的准确对应

本轮必须直接复用已验收模块 `Part3ActualHolomorphicPacketMeasure` 的现有定义；当前 blob
`61e87ad47a5bee5bafbca628df41197dbe5d392c`。

```lean
HolomorphicIndex N := Σ j : ℕ, BasisIndex N (j+1)
holomorphicWeight N v := 2*v.1+2
```

`holomorphicRow N one v n` 是字面 printed 因子乘以

```lean
sieveCoeff N (NeZero.pos N) (v.1+1)
  (formsBasis N (v.1+1) v.2) (originalFrame one) n
```

其中当前 `originalFrame true = cuspOneMatrix`，`originalFrame false = 1`。
本轮无需重新定义 `H` 或另造 native 标签。

| 原物理情形 | 原 H 原子 | 同一 Petersson 标签的对应 |
|---|---|---|
| `0 < m` | `opposite=false`；cusp-one 行频率是 `m.toNat = m.natAbs`；infinity 行频率是 `n`，并取共轭。 | `basisTerm N n m.natAbs (spectralTest l Y₀) v.1 v.2`。 |
| `m < 0` | `opposite=true`，H multiplier 为零；原 cusp-one H row 本来也为零。 | H 加权原子、范数和和复数和全部为零。不能用 `holSpectrum ... m.natAbs` 作为负号 H 贡献。 |

因此成功的完整 H 复数和身份应为同一原 H 标签上的

```lean
(∑' v : HolomorphicIndex N,
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    regularAtom (z := z) t (holomorphicWeight N) RM (holomorphicRow N)
      (decide (m < 0)) l Y₀ m n (.inr (.inl v))) =
  if m < 0 then 0
  else holSpectrum N n m.natAbs (spectralTest l Y₀)
```

这里 `N=z.val`，并由 `z.property` 提供同一个 `NeZero N`。这是待证明的目标形状，不是当前已验收声明。

## 4. 原子规范化的现成供应与准确剩余计算

当前 `OriginalHolomorphicCuspFrames20261110.sieveCoeff_eq_scaled_R` 的完整相关类型为：

```lean
theorem sieveCoeff_eq_scaled_R (N : ℕ) (hN : 0 < N) (r : ℕ)
    (f : CuspForm (levelGroup N) (2*(r : ℤ)))
    (g : SL(2, ℤ)) {n : ℕ} (hn : 0 < n) :
  sieveCoeff N hN r f g n =
    ((4*Real.pi : ℝ) : ℂ)^r * frameR N hN r f g n
```

该模块已在原 oldspace 接受链中使用。它精确适用于两个原 frame；不需要假定新的逐行相等。

令 `k=2j+2`，

\[
c_j=\sqrt{\frac{(2j+1)!}{(4\pi)^{2j+1}}},\qquad
\alpha_j=c_j(4\pi)^{j+1}.
\]

printed 行相对当前 `frameR` 的因子是 `α_j`，而所需标量计算是

\[
\alpha_j^2=4\pi\,\Gamma(2j+2).
\]

当前 `ActualPositiveHolomorphicWeights20261112.holWeight` 定义为

```lean
4 * I^(2*(j+1)) * moment (2*j+1) Φ
```

当前 `OriginalHolomorphicWeightSum20261112.basisTerm` 定义为：

```lean
(Real.Gamma (2*((j+1:ℕ):ℝ)) : ℂ) * holWeight j Φ *
  (conj (frameR N (NeZero.pos N) (j+1)
      (formsBasis N (j+1) i) 1 n) *
    frameR N (NeZero.pos N) (j+1)
      (formsBasis N (j+1) i) cuspOneMatrix h)
```

因此正频率下，原子等式恰为

\[
\frac1{2\pi}\,\mathrm{regularAtom}_H
=4\Gamma(k)i^k\operatorname{moment}_{k-1}(\Phi)
  \overline{R_{\infty}(n)}R_{\mathrm{one}}(m)
=\mathrm{basisTerm}(N,n,m,\Phi,j,i).
\]

两个自然频率的次序必须是 **`n` 在前、`m.natAbs` 在后**。因子 `1/(2π)`、原 multiplier 中的 `2`、printed 两行的 `α²=4πΓ(k)` 正好给出 `4Γ(k)`；没有剩余或丢失的 `2/4/4π`。

未定位到以当前 `holomorphicRow` 和原 `regularAtom` 为端点的现成可调用身份。历史 PrintedHolomorphicRegularNorm 的私有 `scale_sq` 写过同一标量计算，但它不在当前可用进口链中；不能为复用该私有名字恢复历史一般筛。

若暂时不能载入 WeightedPetersson 对象，仍可将本轮原子规范化的右侧写成上面**字面的现有 `frameR` 两 cusp 乘积**，标签保持现有 `HolomorphicIndex`，不定义另一组谱原子或求和接口。以后接入现有 `basisTerm` 只需其定义展开。这是当前真实稿内身份的一个较小切口，而不是用新的谱族替代原目标。

## 5. 完整标签绝对可和：已找到准确声明

源文件 [Part3OriginalHolomorphicWeightSum.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/refs/Part3OriginalHolomorphicWeightSum.lean)，命名空间
`ImbalancedChen.Part3.OriginalHolomorphicWeightSum20261112`：

```lean
theorem holomorphic_absolute (z p b : ℕ) [NeZero z]
    (hp : 0 < p) (hb : 0 < b)
    (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
  Summable (fun t : (Σ j : ℕ, BasisIndex z (j+1)) =>
    ‖basisTerm z p b (spectralTest ell Y) t.1 t.2‖)
```

正物理 mark 时取 `z=N`、`p=n`、`b=m.natAbs`。其 `hp,hb,hY` 恰由原 `hn`、`m>0`、`Y₀>0` 提供，不增加新的解析前提。

这个结论控制每个实际基向量的范数，先于按权分组。它的局部 `weight_cost` 消费完整基 `basis_mass`，而不是从组和的范数反推出各项范数之和。

相比之下，`weighted_petersson` 的相关子句只是

```lean
Summable (fun j : ℕ => ‖∑ i, basisTerm N n h Φ j i‖)
```

组内可能相消，因此这个类型不能直接支付原 `hHol`。

同命名空间的 `holSpectrum` 定义在
[Part3OriginalHolomorphicProjectionMarks.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/refs/Part3OriginalHolomorphicProjectionMarks.lean)：

```lean
def holSpectrum (z p b : ℕ) [NeZero z] (Φ : ℝ → ℂ) : ℂ :=
  ∑' j : ℕ, ∑ i, basisTerm z p b Φ j i
```

在原子等式之后，正号原 H 加权范数与 `‖basisTerm‖` 逐项相等：因为 `1/(2π)≥0`，它正好等于该实标量乘积的复范数。由 `holomorphic_absolute` 得到原 `hHol`，再由范数绝对可和得到复数项可和，按 sigma 重排并使用 `tsum_fintype` 得到同一个 `holSpectrum`。负号所有项为零。这里没有新的求和假设。

### B15 absolute 应用的用途与额外范围

新读 [P3BM001ActualSquareE2W4B15PositiveHolomorphicAbsolute.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/refs/P3BM001ActualSquareE2W4B15PositiveHolomorphicAbsolute.lean) 提供

`ImbalancedChen.Part3.M001.f041ActualBeta_signedPoissonBlock_holomorphic_absolute`。

其结论同样是 full sigma-label 的 `Summable ‖basisTerm‖`，但参数包括实际 `MediumAtom`、原 signed dyadic carrier 的成员 `q`、原 Poisson block 的成员 `n` 和由这些参数构成的 `spectralScale`。证明最后直接调用 `holomorphic_absolute`。

因此它不是更轻的 `sourceTrace` 一般物理 mark 供应。直接选 `holomorphic_absolute` 可保留原 `sourceTrace` 的 `z,m,n,l,Y₀` 参数，不引入无关 carrier 义务；B15 wrapper 在将来具体 Poisson 位置有其用途，但本目标无需导入它。

## 6. 接回原消费位置时保留哪些输入

完整目标若可在已验收缓存和小范围恢复上执行，应分成三项真正推导：

1. 同一 canonical H 的正号加权原子等于现有 `basisTerm`，负号原子为零。
2. 使用现有 full-label `holomorphic_absolute` 支付原 H 范数可和子句。
3. 同一 H 复数和等于 `if m<0 then 0 else holSpectrum N n m.natAbs Φ`。

这些结果可以在原 `sourceTrace` 中重写 H 子句和 H 总和。Maass 的实际标签／行与收敛、逐 cusp 连续项、异常项以及最后全谱几何恒等式仍按原接口处理；本轮不把已登记 Drappeau 外部定理本体转为重证明任务。

该应用只需要消费上一轮的 canonical 定义，不必在证明值中人为引用与 trace 规范化无关的 `holomorphic_packet_integral_le`。不能为了制造一条看板消费路径添加无数学作用的旧 packet 比较。

## 7. 直接 import 图与恢复成本边界

以下都是已读源的字面 imports；没有为了估成本继续递归读它们。

| 已读模块 | 直接 imports |
|---|---|
| `Part3OriginalHolomorphicWeightSum` | `Part3OriginalHolomorphicProjectionMarks`；`Part3OriginalHolomorphicBasisMass`。 |
| `Part3OriginalHolomorphicProjectionMarks` | `Part3OriginalWeightedPetersson`；`Part3PrescribedTensorMarkedModulus`。 |
| `Part3OriginalWeightedPetersson` | `Part3ActualPositiveHolomorphicDiagonal`；`Part3OriginalHolomorphicProjectionPrices`；`Part3OriginalPositiveTestResidual`；`Part3OriginalPositivePeterssonTrace`。 |
| `Part3OriginalHolomorphicBasisMass` | **仅** `Part3OriginalHighStripFourierMass`。 |
| `P3BM001ActualSquareE2W4B15PositiveHolomorphicAbsolute` | `P3BM001ActualSquareE2W4B15PositiveHolomorphic`；`Part3OriginalHolomorphicWeightSum`。 |

最小 full-label 入口应选 `WeightSum`。从上述已见边可列出 10 个不同项目模块名字；这只是当前已知 import 子图，**不是完整递归闭包，也不是 10 个新编译模块**。

协调者的新缓存事实使“仅重验 BasisMass + WeightSum”成为可以核查的候选，但还不是已确认的成本结论。它成立至少要求：

- 已找到的 `WeightedPetersson`、`ProjectionMarks` 对象对应当前准确源码／工具链，并具有可重用的完整已接受祖先路径。
- `ProjectionMarks` 的另一直接依赖 `Part3PrescribedTensorMarkedModulus` 可用。
- `WeightedPetersson` 的四个直接 import 可在已找到的旧缓存中准确复用；它们当前父 overlay 缺失，不能据此假定全局没有对象。
- `BasisMass` 的唯一直接 import `Part3OriginalHighStripFourierMass` 及其既有接受祖先可用。

没有确认这些条件之前，不应宣称只需两次旧源重验，更不能开始从未知边界递归重建旧谱论库。本轮成本核查限于上述精确模块名和已发现对象的 receipt／源码身份；若扩成广链，采用第 4 节局部原子规范化切口。

## 8. 来源、机器证据层级与停止点

完整正文在本轮 `refs/`；当前 blob、源码 SHA-256、direct imports 与已报告缓存层级见
[H_TRACE_SOURCE_METADATA.json](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/H_TRACE_SOURCE_METADATA.json)。

| 源 | 当前 Git blob | 本轮来源 |
|---|---|---|
| `Part3OriginalWeightedPetersson` | `f1415b3121fc7b9f760af2d5bc2ee343fc759596` | 前轮已读正文，重新匹配当前索引。 |
| `Part3OriginalHolomorphicProjectionMarks` | `64db5dd87e613bbc73070dc8def4c9fc01b6247a` | 前轮已读正文，重新匹配当前索引。 |
| `Part3OriginalHolomorphicWeightSum` | `dd7f9b18027f53db3be1ccbed76398f29cce0f31` | 前轮已读正文，重新匹配当前索引。 |
| `P3BM001ActualSquareE2W4B15PositiveHolomorphicAbsolute` | `b6b827d7f1a5e4028f4b6fd2839f6b6e42c66247` | 本轮新增读取 1。 |
| `Part3OriginalHolomorphicBasisMass` | `d1703c256198dfa79ce155168b677f3367bc59c2` | 根节点限定追加的本轮新增读取 2。 |

已发现旧对象的精确目录之一为
`/workspace/p2-migration-20261207/restored/fs/workspace/line-b-f041-weighted-petersson-20261202-1wk8O3/lib/ImbalancedChen/`，包含 `Part3OriginalWeightedPetersson.olean` 与 `Part3OriginalHolomorphicProjectionMarks.olean`。协调者还报告 `positive-contour-20261202-FRu4un` 目录中有相同哈希的对象。本审查未独立打开远端对象、receipt 或该第二目录的完整路径。

准确层级为：当前源码与直接 imports 已固定；两个旧入口对象已有具体发现；其与当前源的接受绑定由协调者继续核对；WeightSum/BasisMass 的小范围恢复是否可行尚待上述有限缓存核查。该层级不等于已完成 full-label supplier 的本轮编译或 kernel。

新增读取停在 **2 / 4**；未恢复旧库、未编译、未改生产、未新建谱族。新增必要祖先、完整 H/S03/F041、S1 与数值覆盖的验收计数在本审查中均为 **0**。
