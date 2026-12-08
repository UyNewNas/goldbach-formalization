# 原 H 原子积分与实际 canonical 全纯基：有界复用审查

基线：`664bea4ff50795021dd9a25bc450833a406ba07b`。
本轮只读消费者、既有 printed 规范及其直接定义依赖。新增当前 Lean 源 **3 / 3**，已停止扩读；未修改生产、未启动远端执行或 Lean 编译。

## 1. 准确结论与最小下一步

**本轮没有定位到可直接调用的“原 H 原子 restricted integral = canonical finite-cutoff/full-basis packet sum”声明。** 已有的实际完整基、printed 泛函、同权完整基比较和两个 cusp 的真实 frame 均可直接作为其供应；不需要构造另一个谱族，也不需要自由 `hRowsMatch`。

`Part3PrintedHolomorphicRegularNorm` 的历史源码提供实际规范的有限和恒等式，但不是上述原子积分接口。当前生产目录的 903 项索引没有这个模块；两个已知精确源码路径在当前 HEAD 均返回 404。因此不能把历史文件直接称为当前已可导入的供应，更不应为本目标恢复其整条 `regular_sieve` 链。本结论不覆盖未枚举的其他仓库路径；本轮也没有探测远端 `.olean` 缓存。

最小真实应用是：在原消费者中使用现有 `holSpectrum` 的字面完整标签类型 `Σ j : ℕ, BasisIndex N (j+1)`，以当前 actual `formsBasis`、`sieveCoeff` 和原 frame 写出字面 printed 行；证明原 H 测度 summand 的截断积分等于同一标签族的有限权重、完整基求和。正号 packet 行直接用已验收 `packetMap_apply` 识别，负号行直接由原 `row` 的非正频率分支化为零。然后有限求和消费已验收的 `holomorphic_formsBasis_packet_le`，保持原 `Xi²*d(N)³*d(A)²` 损失。

这一步仍不自动给出所有经典数据的统一实例、完整 M+H 的 `hDiscretePacket` 或原 `ClassicalInputs`；不能将该必要稿内应用记为完整 F041/S03 的关闭。

## 2. 原 H 消费者的类型与测度

命名空间均为 `ImbalancedChen.Part3.M001.F041Drappeau20261203`。

当前 [DrappeauSignedTrace](sandbox:/workspace/scratch/acc6aae0afc9/b-review/ImbalancedChen/P3BM001ActualSquareE2W4DrappeauSignedTrace.lean) 的定义为：

```lean
abbrev Index (z : ℕ) (M H : Type*) :=
  M ⊕ (H ⊕ (Parameters z × ℝ))

-- regularMeasure 的原 H summand
Measure.sum fun v : H =>
  ENNReal.ofReal (1 / (2 * Real.pi)) •
    Measure.dirac (.inr (.inl v))

row RM RH one (.inr (.inl v)) m =
  if 0 < m then RH one v m.toNat else 0
```

当前 [MediumClassicalSpectralReturn](sandbox:/workspace/scratch/acc6aae0afc9/b-advance/pinned-imports/P3BM001ActualMediumClassicalSpectralReturn.lean) 中的私有定义为：

```lean
regularHeight t k (.inr (.inl v)) = (k v : ℝ) - 1

signedRow z RM RH =
  letI : NeZero z.val := ⟨z.property.ne'⟩
  row RM RH

dephase s A z n =
  P3Period64NativeReconstructionSourceOnly.e
    (-((s * (A : ℤ) * (n : ℤ) : ℤ) : ℝ) / (z : ℝ))
```

原 `regularPacket` 的 cutoff 是 `spectralCut (regularHeight t k) V`，行固定为 `one = true`。两侧频率分别为 `s*A*n` 和 `s*n`，有限支持 `J`、系数 `b` 与 cutoff 不变。原 `H` 仍为结构参数，没有替调用者证明 actual family 身份的字段。

本轮新应用应直接复用这些原定义，或通过 `open private` 展开它们。原 H 测度应使用上述 summand 的字面表达式；不能改用一个仅看起来等价的谱族或测度，并把其与原对象的相等性留作自由输入。

## 3. 已有实际行供应：精确名字与类型

### 3.1 完整标签与基

已定位的当前 `OriginalHolomorphicWeightSum20261112.holSpectrum`（定义在 `Part3OriginalHolomorphicProjectionMarks`）使用

```lean
∑' j : ℕ, ∑ i : BasisIndex N (j+1), basisTerm N m h Φ j i
```

其实际基是
`OriginalHolomorphicPeterssonSpace20261112.formsBasis N (j+1)`。
完整标签类型因此已经是现有 canonical spectrum 的 `Σ j, BasisIndex N (j+1)`；在原 consumer 中使用这一字面类型是绑定现有谱，而不是选择部分谱族。每个权的 `BasisIndex` 有现成 `Fintype`；它们的可数并适配原 countable atomic measure。

### 3.2 当前原 frame 的真正定义位置

当前 [Part3OriginalPoincareFrame.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/refs/Part3OriginalPoincareFrame.lean) 在命名空间
`ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110` 中定义：

```lean
def originalFrame (one : Bool) : SL(2, ℤ) :=
  if one then cuspOneMatrix else 1
```

它不在当前 `Part3ActualContinuousPoincarePairing` 文件体内重新定义；后者只是使用这个既有声明。该区别避免再次追错定义模块。

### 3.3 已接受的正 cusp-one printed 行与 packet

命名空间 `ImbalancedChen.Part3.ActualHolomorphicPacket20261209` 中已有：

```lean
printedCoeffMap (N j : ℕ) [NeZero N] (n : ℕ) :
  Forms N (j+1) →ₗ[ℂ] ℂ

printedCoeffMap_apply (N j : ℕ) [NeZero N] (n : ℕ)
    (f : Forms N (j+1)) :
  printedCoeffMap N j n f =
    (Real.sqrt (((2*j+1).factorial : ℝ) /
      (4*Real.pi)^(2*j+1)) : ℂ) *
      sieveCoeff N (NeZero.pos N) (j+1) f cuspOneMatrix n
```

`printedCoeffMap_apply` 对所有自然频率有效；这个系数绑定不需要额外 `n>0`。
`packetMap_apply` 已将相同的 `J,b,A`、原 `dephase 1 A N n` 与该系数在 `A*n` 处的有限和精确展开。主目标可直接消费它，不必再重做 Fourier 线性、相位取消或 Riesz/Parseval。

实际 canonical `RH` 应当取原字面 printed 系数作用于 `formsBasis`：

```lean
fun (one : Bool) (p : Σ j : ℕ, BasisIndex N (j+1)) (n : ℕ) =>
  (Real.sqrt (((2*p.1+1).factorial : ℝ) /
    (4*Real.pi)^(2*p.1+1)) : ℂ) *
    sieveCoeff N (NeZero.pos N) (p.1+1)
      (formsBasis N (p.1+1) p.2) (originalFrame one) n
```

这段是本报告描述待绑定的**具体表达式**，不是新增已验证声明。其 `one=true` 分支与 `printedCoeffMap` 的关系由现成 `_apply` 加 `originalFrame` 的定义化简得出。`one=false` 分支保持原 infinity frame；不把任意另一行参数作为匹配前提。

整数权取原 `k(p)=2*p.1+2`。于是 `(k(p):ℝ)-1 = 2*(p.1:ℝ)+1`，cutoff 精确对应原权重边界。

## 4. 历史 PrintedHolomorphicRegularNorm 的内容与当前缺口

历史已审文件为 [Part3PrintedHolomorphicRegularNorm.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-oldspace/refs/Part3PrintedHolomorphicRegularNorm.lean)，blob
`cdefdca0c1a495905da8dfa4905a9f3649ab1fe3`，来自历史 HEAD
`fa22a56829ee880404516a36d498ce27dcb32f92`。

它的命名空间为 `ImbalancedChen.Part3.PrintedHolomorphicRegularNorm20261123`，主要接口如下。

| 已有历史声明 | 精确用途 | 与本次原 H 积分目标的差异 |
|---|---|---|
| `printedCoeff q j one f n` | 原 factorial 规范乘以 `sieveCoeff ... (originalFrame one)`。 | 是逐 form、逐频率系数；没有固定 `formsBasis` 或原 `RH` tuple。 |
| `printed_shell_eq ... (basis : WeightBasis q j)` | `1/(2π)` 乘该权完整基的 printed packet 平方和，等于 `2 * shell`。 | 是有限和规范转换，没有 `Measure.sum/dirac`、`Index` 或原 cutoff 积分。 |
| `printed_cumulative_eq ... (bases : ∀ j, WeightBasis q j)` | 对历史 `weights T` 汇总上一恒等式。 | 仍为有限权求和；`bases` 由调用者给出，没有自动指定 current canonical `formsBasis`。 |
| `Atom q` | `Σ j : ℕ, BasisIndex q (j+1)`。 | 与 current `holSpectrum` 的标签字面相同，但当前生产目录未提供该历史名字。 |
| `atomHeight q p` | 历史 `order p.1`。 | 需要与原 `(k p:ℝ)-1` 精确识别；名字本身没有完成原 consumer 绑定。 |
| `measuredRow q one S a bases p` | `sqrt(1/(2π))` 乘一个已经选定 `S,a` 的 packet。 | 它不是 `RH : Bool → H → ℕ → ℂ`；把它用作原 RH 会提前固定 packet，且原原子测度会再次引入 `1/(2π)`。 |
| `finite_cumulative` | 对任意 `F : Finset (Atom q)` 的 `heightCut F` 给出 dyadic large-sieve 能量界。 | 这是绝对筛界；不是全原子测度的积分恒等式，也不是同一 `J,b` 的相对 `A→1` packet 比较。 |

当前 HEAD 下只对以下精确路径作存在性查询，均为 404：

- `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3PrintedHolomorphicRegularNorm.lean`
- `docs/source-only/20261123-resume/ten-task-continuation/ImbalancedChen/Part3PrintedHolomorphicRegularNorm.lean`

当前 903 项 production 索引也没有 `Part3OriginalRegularThreeMeasures`、`Part3OriginalRegularHolomorphicCumulative` 或 `Part3OriginalRegularHolomorphicWeight`。历史 printed 模块首个 import 是 `Part3OriginalRegularThreeMeasures`；为几个定义恢复这条一般筛链会超出本次最小适配。现成 `printedCoeffMap_apply` 已在当前已接受代码中给出所需 cusp-one 字面规范。

## 5. WeightedPetersson 的精确公式与 trace 原子规范

本节只做已读源上的代数核对，不新增 Lean 声明或验收，也不把它列成本轮积分主目标的前置依赖。

当前 [Part3OriginalWeightedPetersson.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/refs/Part3OriginalWeightedPetersson.lean) 在命名空间
`ImbalancedChen.Part3.OriginalHolomorphicWeightSum20261112` 中定义：

```lean
def basisTerm (N m h : ℕ) [NeZero N] (Φ : ℝ → ℂ)
    (j : ℕ) (i : BasisIndex N (j+1)) : ℂ :=
  (Real.Gamma (2*((j+1:ℕ):ℝ)) : ℂ) * holWeight j Φ *
    (conj (frameR N (NeZero.pos N) (j+1)
        (formsBasis N (j+1) i) 1 m) *
      frameR N (NeZero.pos N) (j+1)
        (formsBasis N (j+1) i) cuspOneMatrix h)
```

所以前一个自然参数 `m` 是 infinity 行频率、后一个 `h` 是 cusp-one 行频率；顺序必须保留。它不是 `frameR_true(m) * conj(frameR_false(h))`。

同文件的现成 `weighted_basis` 的类型是

```lean
weighted_basis (N m h : ℕ) [NeZero N] (Φ : ℝ → ℂ) (j : ℕ) :
  multiplier Φ j *
    OriginalPositivePeterssonTrace20261112.spectrum N (j+1) m h =
      ∑ i, basisTerm N m h Φ j i
```

它是实际两 cusp Petersson trace 的同权全基恒等式，不能直接充作原 H packet 原子积分恒等式。

复用当前 `ActualPositiveHolomorphicWeights20261112.holWeight` 的定义：

```lean
holWeight j Φ = 4 * I^(2*(j+1)) * moment (2*j+1) Φ
```

令 `k=2*j+2`，并记

\[
c_j=\sqrt{\frac{(2j+1)!}{(4\pi)^{2j+1}}},\qquad
\alpha_j=c_j(4\pi)^{j+1}.
\]

已接受的 `OriginalHolomorphicCuspFrames20261110.sieveCoeff_eq_scaled_R` 对正自然频率给出

\[
\mathrm{sieveCoeff}_{N,j+1,g}(n)
=(4\pi)^{j+1}\,\mathrm{frameR}_{N,j+1,g}(n).
\]

因此 printed 行是 `α_j * frameR`，并有标量计算

\[
\alpha_j^2=4\pi\,\Gamma(2j+2).
\]

其中只用平方根平方、自然数幂和 `Gamma_nat_eq_factorial`。历史 printed 文件的私有 `scale_sq` 已写过这一计算，但该私有声明不是本轮已确定的当前可导入供应。

当 `m,h>0` 时，canonical printed 两行的原 H 原子恰满足以下**待形式化的具体等式**：

\[
\begin{aligned}
&\frac1{2\pi}\,
 \left(2i^{k}\operatorname{moment}_{k-1}(\Phi)\right)
 P_{\mathrm{one}}(h)\,\overline{P_{\infty}(m)}\\
&\quad=4\Gamma(k)i^k\operatorname{moment}_{k-1}(\Phi)
 \overline{R_{\infty}(m)}R_{\mathrm{one}}(h)
 =\operatorname{basisTerm}(N,m,h,\Phi,j,i).
\end{aligned}
\]

左侧就是原 `regularAtom` 在 H 标签 `(j,i)`、物理 mark `(h:ℤ)`、自然频率 `m` 处，再乘原原子权 `1/(2π)`；正号 `opposite=false`。这里没有缺失的 2、4 或 `4π` 因子。它与同一 `basisTerm` 的对应在数学上是直接的有限规范化等式。

**该 traceAtom 等式不是本次原 H packet 积分身份的必要条件。** 主目标可以全程停留在当前 `printedCoeffMap/packetMap`；若把 traceAtom 形式化还要求引入当前未缓存的 WeightedPetersson/Gamma 链，明确留待后续，不为它扩充本次依赖或恢复历史 sieve。

## 6. 原积分应用的最小目标形状

令 `N=z.val`，把原 `H` 实例化为既有 canonical sigma 标签，并使用第 3 节的实际 printed `RH` 和整数权 `k`。令 `μH` 仅作为第 2 节原 H summand 字面表达式的记号。对原 `A>0`、`J,b`、`∀n∈J,0<n`，建议的第一条真实应用为

\[
\begin{aligned}
&\int_{|\mathrm{regularHeight}|\le V}
\left|\sum_{n\in J} b_n\,\mathrm{dephase}(1,A,N,n)\,
 \mathrm{signedRow}(\mathrm{true},v,An)\right|^2\,d\mu_H(v)\\
&\quad=\frac1{2\pi}\sum_{j:\,|2j+1|\le V}
 \sum_{i\in\mathrm{BasisIndex}(N,j+1)}
 \left|\mathrm{packetMap}(N,j,A,J,b)
        (\mathrm{formsBasis}_{N,j+1}(i))\right|^2.
\end{aligned}
\]

右侧的权重索引应以有限 carrier 加**原 cutoff predicate** 表达，证明其成员恰为 `|2*j+1|≤V`；不能擅自改变边界或默认使用历史 `weights`。这里只是对已有 countable family 的有限高度支持作积分，不是另造一个 H。

类型适配的全部义务是：

- `z : ℕ+` 与已有系数供应的 `N : ℕ [NeZero N]` 通过 `N=z.val` 对齐。
- Sigma 标签的离散可测结构与原 `MeasurableSingletonClass` 对齐；各权有限，有限 cutoff 使原 H integrand 的支持有限。
- 正号 `Int.toNat` 的自然频率化简，并用 `printedCoeffMap_apply`/`packetMap_apply` 识别实际 packet；不输入行匹配假设。
- H 原子权 `1/(2π)` 仅计一次，原 `regularHeight` 在 H 上精确化为 `2*j+1`。
- 负号所有 mark 为非正，原 `row` 的 H 分支为零；两侧积分均为零。

之后对同一有限权 carrier 逐权使用已验收的 `holomorphic_formsBasis_packet_le`。它的损失 `Xi²*d(N)³*d(A)²` 不依赖 `j`，故可提到有限和外；不增加权重数量、oldspace 块数或 `J.card` 损失。各权实际几何分解、原标量界和 ABL 关系继续作为原登记低层输入，不以一个假定的全 H 能量界替代它们。

## 7. 来源与停止点

本轮新增当前源的准确字节均与 [current-source-index.json](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/current-source-index.json) 一致；完整 metadata 见 [H_BINDING_SOURCE_METADATA.json](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/H_BINDING_SOURCE_METADATA.json)。

| 新增当前源 | Git blob | 用途 |
|---|---|---|
| `Part3OriginalWeightedPetersson.lean` | `f1415b3121fc7b9f760af2d5bc2ee343fc759596` | exact `basisTerm`、实际基和两 cusp 次序。 |
| `Part3ActualContinuousPoincarePairing.lean` | `4a45ae708b77ce967beee9010de5cbe56165683d` | 确认它只消费 `originalFrame`，不在文件体定义该名字。 |
| `Part3OriginalPoincareFrame.lean` | `d023330ea7390dd6986e33a2e8e28e8ab6fcbc9c` | 当前 `originalFrame` 的准确声明与两布尔分支。 |

复用本地 `DrappeauSignedTrace`、`MediumClassicalSpectralReturn`、`ActualPositiveHolomorphicWeights` 与已验收 oldspace 模块的字节也分别核对当前索引一致。

新增源读取已达 3 份，停止检索。新增生产修改、Lean 编译、内核验收和数学闭合计数均为 **0**；报告仅支持根节点选择上述有界真实应用，不扩大外部证明范围。

## 8. 后续复用元数据静态复核：源码与缓存验收分开记录

本节只复核本轮 `reuse-source-metadata.json` 的 9 条记录与前述 3 条源码审查记录，不重新运行编译、内核或远端对象验证，也不刷新前文审查时的机器状态。

9 条 `repo_path` 和 `git_blob` 均与基线 `664bea4ff50795021dd9a25bc450833a406ba07b` 的当前生产索引匹配。角色全部为 `cached_accepted`、`rebuilt = false`。直接／传递关系与本轮生产模块的两个 import 一致：

| 关系 | 模块 |
|---|---|
| 直接 | `Part3ActualHolomorphicPacketAssembly`、`P3BM001ActualContinuousPacket`。 |
| 传递 | `Part3ActualHolomorphicOldspacePacket`、`Part3OriginalHolomorphicPeterssonSpace`、`Part3OriginalHolomorphicCuspFrames`、`Part3NativePeriod64Reconstruction`、`P3BM001ActualSquareE2W4DrappeauSignedTrace`、`P3BM001ActualMediumClassicalSpectralReturn`、`Part3OriginalPoincareFrame`。 |

`H_BINDING_SOURCE_METADATA.json` 的 3 条记录是有界源码阅读的字节身份，不是本轮编译记录，也不是 3 个新证明供应。两份记录共同涉及的 `Part3OriginalPoincareFrame`，其 Git blob 与源码 SHA-256 完全相同；其他两个审查引用不能仅凭出现在该文件中就记作本轮实际 value 消费。

`reuse-source-metadata.json` 中的 `expected_object_sha256` 是**已有验收缓存对象的预期身份**。本次静态复核没有读取远端 `.olean`。后续消费脚本会实算当前 `lib` 中的对象哈希并与其比较；比较成功只能表述为“当前使用的对象与所绑定的已验收缓存对象一致”，不能表述为“9 个旧源码与对象在本轮重新编译／重新验收”。旧对象的验收来源仍由各项 `object_hash_provenance` 和父接受链提供。

特别是 `Part3OriginalPoincareFrame` 已明确写出：父对象为已测量的接受缓存对象，当前固定源码身份单独记录，没有宣称本轮 fresh compile。这个限定准确，后续摘要应保留其含义，不把它升级成此次重新生成的 source-object 对应证书。

本次未发现需要更改这两份元数据的实质性身份或关系错误。建议最终计数使用“**9 项接受缓存复用绑定，2 个直接 import、7 项传递供应，旧模块重编 0**”；当前对象哈希比较的通过状态须以消费脚本实际回执为准。
