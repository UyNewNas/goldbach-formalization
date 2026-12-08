# 原 canonical H 与 regularAtom / holSpectrum：求和复用审查

> 根节点后续验收补记：本文保留有界检索阶段的判断。最终缓存边界已收敛为26个历史对象＋4个原字节恢复模块；6 strict、6新/恢复 kernel和26历史 kernel全通过。新 canonical H full-label sum与私有原应用已通过82,131声明完整闭包及18必需／5观察项实际value路径。精确当前状态以同目录 README、ROOT_CONSUMPTION、TERMINAL_DELTA 和机器回执为准。

基线：`768f10dc36e35f867126a65f79ebd53581226883`。  
分支：`codex/line-b-m001-actual-s1-20261201`。  
范围：主线 B，同一个 canonical H 的实际 printed/native trace 归一化祖先；
完整 H 经典实例、Maass 和最终 CR 保持开放。

**结论：数学上已有有限的 sum-Dirac／sigma 重排路线，不必重建无限收敛
框架；但现成 full-label absolute 源码与本轮可用接受对象必须分开。**
父缓存当前实查缺少命名 `basisTerm`、`holSpectrum` 及其专用绝对收敛路线
的四个对象。最终消费范围由根代理的有界对象查找决定。本审查不恢复该
依赖链，也不创建带新行匹配、能量或可和性输入的替代接口。

## 1. 本轮读取与字节身份

当前索引为同目录 `current-source-index.json`，对应生产 tree
`b47c06400b19d406946a9158538737f2324c537c`；`BASELINE.json` 记录上述 HEAD、
904 个生产条目和父工作区
`/workspace/b-f041-holomorphic-measure-20261209-r1`。

本代理新增读取当前工程源恰为两份，均先与该索引逐字节核对：

| 当前源 | Git blob | 本地 SHA256 |
| --- | --- | --- |
| `P3BM001ActualSquareE2W4DrappeauSignedTrace.lean` | `fcd1b015e6ca2bfed6361dead6adca27e8a36ced` | `4f32fc86bd2ee7e27b62c199fab32be5eccd80a7890ca1fcd81f9620fcddad0c` |
| `P3BM001ActualSquareE2W4TraceConvergence.lean` | `ec64fcc88fabcd6b87afb7bbc964206c1ed6afa0` | `8c04100c76d038c3706b3ab80809dfe08300652a8920fcaa3270839900241169` |

读取位置：

- [SignedTrace 当前字节](sandbox:/workspace/scratch/acc6aae0afc9/b-review/ImbalancedChen/P3BM001ActualSquareE2W4DrappeauSignedTrace.lean)
- [已接受 TraceConvergence 源](sandbox:/workspace/scratch/acc6aae0afc9/b-next/accepted/src/ImbalancedChen/P3BM001ActualSquareE2W4TraceConvergence.lean)

另核对上轮已付的
[Part3ActualHolomorphicPacketMeasure.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/accepted/src/ImbalancedChen/Part3ActualHolomorphicPacketMeasure.lean)：
当前索引 blob 为 `61e87ad47a5bee5bafbca628df41197dbe5d392c`，与 accepted
文件相同；SHA256 为
`c16ef5e8332a0c94ea836983d828cdcf65b774df38337939236f3b4f96214882`。

`holSpectrum` 与 flattened absolute 的声明由同轮另一代理在其有界预算内
核对并共享，本代理没有新增第三份正文读取。没有排远端任务、运行编译、
修改生产或写入依赖未知新 theorem 的候选片段。

## 2. 原 sourceTrace 的准确对象与参数次序

命名空间固定为
`ImbalancedChen.Part3.M001.F041Drappeau20261203`。

原 `regularAtom` 的显式参数顺序是：

```lean
regularAtom (z := z) t k RM RH opposite l Y₀ m n v
```

其中 `z : ℕ+`，`m : ℤ`，`n : ℕ`；`t : M → ℝ`，`k : H → ℕ`，
`RM : Bool → M → ℤ → ℂ`，`RH : Bool → H → ℕ → ℂ`。定义的乘法次序为

```lean
multiplier t k opposite l Y₀ v * row RM RH true v m *
  conj (row RM RH false v (n : ℤ))
```

**它不含 packet 的 `dephase`。** 本轮 trace 身份不能把前轮 packet 去相位
额外带入这里。两个 observing cusps 的顺序是：未共轭的 `true` 行取标记
`m`，共轭的 `false` 行取正标记 `n`。

原 `sourceTrace` 的参数顺序为：

```lean
sourceTrace z t k RM RH level lambda RE l Y₀ m n
```

它在内部设

```lean
G := regularAtom (z := z) t k RM RH (decide (m < 0)) l Y₀ m n
```

第二个收敛合取项准确为

```lean
Summable (fun v : H =>
  (1 / (2 * Real.pi)) * ‖G (.inr (.inl v))‖)
```

最后的 componentwise trace 等式中的 H 项准确为

```lean
∑' v : H, ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))
```

`termwise_trace` 的局部变量 `hHol` 则证明

```lean
(∫ v, G v ∂μH) =
  ∑' v : H, ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))
```

其中 `μH` 正是 `Measure.sum` 的原 `1/(2*pi)` Dirac 项。`hHol` 是该证明
内部的 `have`，不是可单独调用的公开 theorem。其证明只调用
`integral_sum_dirac`，再用 `ENNReal.toReal_ofReal` 和
`Complex.real_smul` 保留原复标量。无需为本轮重写一个一般 sum-Dirac 框架。

## 3. 上轮 H cutoff 已付什么、没有付什么

上轮已接受的 canonical 数据仍为

```lean
HolomorphicIndex N := Σ j : ℕ, BasisIndex N (j + 1)
holomorphicWeight N p := 2 * p.1 + 2
```

`holomorphicRow` 在现有实际 `formsBasis` 上，用原 `sieveCoeff`、两个
`originalFrame` 及 printed 归一化定义。`holomorphicMeasure` 正是上述原
H Dirac measure。

上轮 `holomorphic_cut_integral` 证明原 `|k-1|≤V` 下的内部可积性与有限
完整基和；`holomorphic_packet_integral_le` 对同一 `J,b` 给出原相对损失。
这些已经支付的事实不应重证。

但是本轮 trace 使用无 cutoff 的复值 `regularAtom`，包含 Bessel multiplier
和两 cusp 行的共轭乘积。仅有每个有限 cutoff 的可积性，不能推出它在整个
H 族上的绝对可和，也不能直接消去 `V`。这个差别需要用**已有收敛供应**
支付，不能把有限结果误登记为完整 `sourceTrace` 的第二合取项。

## 4. 已接受 TraceConvergence 的真实复用入口

当前已接受模块提供私有证明

```lean
regularAtom_integrable_of_test_sieve
  z t k RM RH Creg DN DM J₀ hδ hδ'
  l hY₀ hm hn hMultiplier hTest hSieve
```

原条件保持：`0≤δ≤1/4`、`Y₀>0`、`m≠0`、`n>0`，以及原 S08 test
和 S05 regular-sieve 界；`hMultiplier` 是原 multiplier 的可测性。
其结论直接是

```lean
Integrable
  (regularAtom (z := z) t k RM RH (decide (m < 0)) l Y₀ m n)
  (regularMeasure t)
```

不需要先给完整 trace 等式。若当前消费已带原 `hTest` / `hSieve`，可通过
`open private ... from ImbalancedChen.P3BM001ActualSquareE2W4TraceConvergence`
直接复用这个证明，保留原调用顺序，不重复其高度壳层分析。

对 `regularMeasure = μM + μH + μE`，该模块已经演示提取：

```lean
have iH : Integrable G μH :=
  hAll.left_of_add_measure.right_of_add_measure
have hH : Summable (fun v : H =>
    (1 / (2 * Real.pi)) * ‖G (.inr (.inl v))‖) := by
  simpa only [ENNReal.toReal_ofReal hhp] using iH.summable_of_dirac
```

这就是原 `sourceTrace` 的准确 H 绝对收敛项。它是已接受原证明体中的
现成路径，不是本轮新收敛定理。

需要避免的循环：公开 `sourceTrace_of_classical_bounds` 和私有
`sourceTrace_of_regularAtom_integrable` 都还接受完整 `hTrace` componentwise
等式。不能先假设这个完整等式，再用它的输出证明当前尚缺的 H trace 绑定。
若只需要 `hH`，应复用前面的 integrability helper，而不是这个完整 wrapper。

## 5. holSpectrum 的数学求和接口

另一代理核对的当前定义与声明为：

```lean
-- Part3OriginalHolomorphicProjectionMarks.lean 中的当前定义
holSpectrum z p b Φ := ∑' j : ℕ, ∑ i, basisTerm z p b Φ j i

-- OriginalHolomorphicWeightSum20261112
holomorphic_absolute (z p b : ℕ) [NeZero z]
  (hp : 0 < p) (hb : 0 < b) (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
  Summable (fun t : (Σ j : ℕ, BasisIndex z (j + 1)) =>
    ‖basisTerm z p b (spectralTest ell Y) t.1 t.2‖)
```

这里保留另一代理已核对的 `holSpectrum` 参数顺序，不根据物理标记名称
自行交换两个自然数参数。其相关源身份为：

- `Part3OriginalHolomorphicProjectionMarks.lean`：
  `64db5dd87e613bbc73070dc8def4c9fc01b6247a`。
- `Part3OriginalHolomorphicWeightSum.lean`：
  `dd7f9b18027f53db3be1ccbed76398f29cce0f31`。

正物理标记 `m : ℤ`、`m>0` 与 `n : ℕ`、`n>0` 对应 **`p=n`、
`b=m.natAbs`**。原因是原 `basisTerm` 的未加权行乘积按
`conj (frameR infinity p) * frameR cuspOne b` 排列；这与原 `regularAtom`
的 `true m * conj (false n)` 通过复数乘法交换相符，不是取整体共轭或
把 `m,n` 对调后忽略相位。

若精确逐原子归一化证明得到

\[
\left(\frac1{2\pi}:\mathbb C\right)
G(\iota_H(j,i))
=\mathrm{basisTerm}(N,n,|m|,\mathrm{spectralTest}(\ell,Y);j,i),
\]

则完整 H 转换只需以下现成操作：

1. 用 flattened `holomorphic_absolute` 及逐原子等式的范数，得到准确
   `hH : Summable (fun p => (1/(2*pi))*‖G (ιH p)‖)`。
2. 用 `integrable_sum_dirac` 支付 `Integrable G μH`。
3. 用已有 `integral_sum_dirac` 把 H 积分转为 sigma 标签上的原加权项。
4. `Summable.of_norm` 将已知逐标签范数可和转换为复项可和；
   `Summable.tsum_sigma` 给出 sigma 到嵌套 tsum 的合法重排。
5. 每个 `BasisIndex` 有限，以 `tsum_fintype` 把内层改为完整基有限和，
   结果按定义就是同一 `holSpectrum`。

若 `hH` 已由第 4 节的既有 S05/S08 收敛路径得到，则同一个逐原子身份也
可把 `hH` 转到 `basisTerm` 的 full-label absolute；不必重证或另假设可和性。

**不能用较弱的** `Summable (fun j => ‖∑ i, basisTerm ... j i‖)` 替代上述
full-label absolute。每权基和可能有相消，该弱结论不支付 sigma 重排。
`WeightedPetersson.weighted_petersson` 的该类外层结论本身不足以跳过此步。

负物理标记下，原 `multiplier` 的 H 分支在 `opposite=true` 时已经为零，
原 H `row` 的非正频率分支也为零。故可直接证明 H 原子、积分和该分支的
绝对收敛零式；不调用正标记 `holomorphic_absolute`，也不新增负谱对象。

## 6. 必须区分源码供应与缓存供应

根代理已实查当前父缓存缺少以下四个 `.olean`：

- `Part3OriginalWeightedPetersson`；
- `Part3OriginalHolomorphicProjectionMarks`；
- `Part3OriginalHolomorphicWeightSum`；
- `P3BM001ActualSquareE2W4B15PositiveHolomorphicAbsolute`。

另一代理进一步确认 B15 absolute 入口只是调用 `holomorphic_absolute` 的
物理 carrier wrapper，不构成更轻的缓存入口。其有界依赖审查还遇到未核
对象边界，因此不能由“源码里有 theorem”推定本轮已能零成本 import。

当前状态应分别记为：

| 项目 | 状态 |
| --- | --- |
| 原 sum-Dirac／indicator／有限 cutoff 技巧 | 上轮已接受并可复用 |
| 原 TraceConvergence 的一般 `regularAtom` 可积性与 hH 提取 | 已接受源与对象可复用，原 hTest/hSieve 输入保持 |
| 专用 flattened holomorphic absolute | 当前源码声明已定位；不能据此声称父缓存已具备 |
| 命名 `basisTerm` / `holSpectrum` 的对象链 | 当前缺对象，根代理正作一次有界精确查找 |
| 新 canonical H 无截断 trace 绑定 | 尚未验收；不建立带新假设的替代成品 |

即使使用已有通用收敛路径避免恢复 WeightSum/B15Absolute，命名
`basisTerm/holSpectrum` 仍要求 WeightedPetersson/ProjectionMarks 的对象；
这一缓存边界不会因 `hH` 已可导出而自动消失。

`integral_sum_dirac` 在有限维目标空间上可以给出 totalized 积分／tsum
恒等式，但这不能替代原 `sourceTrace` 明确要求的绝对收敛合取项，更不能
无条件许可 sigma 重排。

## 7. 本轮最小实施与停止边界

若根代理的精确对象查找支付所需已有模块，则可在真实逐原子归一化证明后
按第 5 节的短链完成 H 积分／holSpectrum 的实际绑定。该链使用同一个
canonical H、原两 cusp、原 `regularAtom` 参数顺序和原 `1/(2*pi)`，
不需要重建无限收敛框架。

若所需对象恢复会扩大到 general 库或新的谱论证明，本轮应收至**实际
printed 行与原 native frameR trace atom 的必要逐原子归一化身份**。
这仍是原目标所需的稿内祖先；完整 `holSpectrum` 及 absolute 消费应准确
保留未付，不能另定义一个替代“谱和”来回避原对象。

按照根代理最新指令，本代理只交此纯审查，没有写依赖未知 theorem 名的
候选 `.part`，没有恢复任何上游模块，没有增加 `hRowsMatch`、能量、求和
身份或可和性前提。后续实际消费实现等待缓存决定。

无论选择哪一条受控实施路径，完整 H 经典实例、完整 trace/S01/S03/F041
接合、Maass、最终统一 CR、F043 signed tail、hUpper、S1 和数值覆盖都不因
本次复用审查而增加完成项。原八字段与外部定理本体边界不变。
