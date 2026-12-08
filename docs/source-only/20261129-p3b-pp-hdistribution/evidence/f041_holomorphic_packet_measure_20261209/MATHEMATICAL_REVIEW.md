# 原 S03 全纯原子测度与有限 cutoff：数学与范围复核

## 结论与机器状态

**数学与范围审查 PASS；未发现实质数学错误或目标型新增前提。** 本模块在同一实际 canonical H sigma 族上，证明原有限高度 H 原子积分的精确有限和身份与受限可积性，逐权实际消费已接受的 `holomorphic_formsBasis_packet_le`，得到损失

\[
\Xi^2d(N)^3d(A)^2
\]

的原两符号 H 比较。正号使用实际固定权供应；负号由原 H 行的非正频率零延拓处理。

**当前机器状态：核心验收 PASS——严格编译 2/2、独立 leanchecker 2/2、完整 type/value 闭包、value-only 路径与复用绑定均通过。归档和 fresh restore 仍由根代理进行，尚待最终回执。** 根节点回执任务 `9333c820603b478c945f1152092c59f9` 确认生产严格编译用时 **29.459 秒**，生产源码 SHA-256 为 `c16ef5e8332a0c94ea836983d828cdcf65b774df38337939236f3b4f96214882`，该生产对象未因应用收尾重新编译。应用任务 `e8a51959342a4f55bccb8912bca45a35` 严格编译 PASS，用时 **23.102471705 秒**，最终源码 SHA-256 为 `b879c2e05b060582f3ab259c296764d4ff7eb8d60cfd0eccca1cf449138fb173`。本审查员重算本地最终应用源码哈希与回执一致。

根节点最终验证任务 `36c9195138c94c7390e3a43e56bf5eae` 的实测结果为：

| 项目 | 结果 |
| --- | --- |
| 生产独立 leanchecker | exit 0，12.097137523 秒 |
| 应用独立 leanchecker | exit 0，9.539627318 秒 |
| 完整 type/value 闭包审计 | exit 0，33.358911237 秒 |
| 完整闭包 | 67,706 个声明 |
| 项目声明 / 模块 | 350 / 46 |
| unresolved | 0 |
| 直接根 | 7 |
| 公理 | `propext`、`Classical.choice`、`Quot.sound` |
| 独立 Python value-only 路径 | 23 条：6 个新证明、4 个实际定义、13 个既有供应 |
| 可选 alias | `HolomorphicIndex`、`signedRow` 均实际 value 可达 |
| 复用绑定 | 9 个，全部对象哈希匹配 |
| 旧依赖重编 | 0 |

以上是根节点提供的核心机器回执；归档完成与 fresh restore 成功不在此预填。

应用 `.olean` 的根节点回执 SHA-256 为 `b37d53404ae334b463e7567c7aa0c7bc8b248f0df7306dc976b5f25c5307268a`。机器日志与对象由根节点归档，本审查员没有独立重放编译或核验。

本审查员没有编译、修改生产证明或展开新源码。数学增量范围限定为 **1 个必要的稿内测度汇总/实际身份祖先**；完整 F 公式、S1 闭合和 coverage 增量均为 **0**。

## 1. 审查快照

基线：`664bea4ff50795021dd9a25bc450833a406ba07b`。只审查以下两份源码，并复读根节点所指的 level / cast 收尾：

| 文件 | 当前审查快照 SHA-256 |
| --- | --- |
| `/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/Part3ActualHolomorphicPacketMeasure.lean` | `c16ef5e8332a0c94ea836983d828cdcf65b774df38337939236f3b4f96214882` |
| `/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/HolomorphicMeasureApplicationCheck.lean` | `b879c2e05b060582f3ab259c296764d4ff7eb8d60cfd0eccca1cf449138fb173` |

实际来源与准入边界沿用同目录 `ADMISSION.md` 和 `ADMISSION_REVIEW.md`；没有追加当前或历史谱论模块调查。

## 2. H 类型、权与两 cusp printed 行

`HolomorphicIndex N` 是字面的

```lean
Σ j : ℕ, BasisIndex N (j + 1)
```

与既有 `holSpectrum` 的全权完整基索引相同。每个标签使用原 `formsBasis N (j+1)`，不是某个 oldspace 的部分基，也没有另选一组自由谱行。`holomorphicWeight N v = 2*v.1+2` 保持原整数权；因此 H 上的原 `regularHeight` 恰为 `2*j+1`。

`holomorphicRow` 对两个 observing cusp 都按同一规范定义：

\[
R_H(\mathrm{one},(j,i),n)
=\sqrt{\frac{(2j+1)!}{(4\pi)^{2j+1}}}\,
\operatorname{sieveCoeff}\bigl(N,j+1,
\operatorname{formsBasis}(N,j+1)(i),
\operatorname{originalFrame}(\mathrm{one}),n\bigr).
\]

因此原 `originalFrame` 选择被直接保留：`true` 为原 cusp-one 矩阵，`false` 为原 frame `1`。`holomorphic_row_positive` 通过原定义与 `printedCoeffMap_apply` 实际证明 cusp-one 正频率行身份，没有自由 `hRowsMatch`。

printed 常数内的 factorial 与 `4*pi` 幂保持不变；原 Petersson 空间和范数继续沿用已接受模块。当前没有把 `frameR` 与 `sieveCoeff` 的不同规范混用，也没有额外加入或遗漏其频率幂转换。

这支付了本次 packet 使用的实际行定义和 cusp-one 桥接；它不等于已经证明原 trace 中两 cusp 产品、全部 multiplier 与 `holSpectrum` 的完整同族恒等式。

## 3. 原 H 原子测度保持字面一致

`holomorphicMeasure N` 定义为

```lean
Measure.sum fun v : HolomorphicIndex N =>
  ENNReal.ofReal (1 / (2 * Real.pi)) •
    Measure.dirac (.inr (.inl v))
```

其环境是原 `Index N M (HolomorphicIndex N)`。这正是原 regularMeasure 的 H summand；原权 `1/(2*pi)` 留在测度中，没有再次吸入已经 printed 的系数。

H 的可测空间取离散空间；该 sigma 族可数且单点可测。原 sum 空间、cusp 空间和 `M` 的结构实例用于原测度与 cut，不是新增谱理论前提。`M,t,RM` 出现在同一原 ambient Index 中，测度只支撑于 H 标签；本模块没有据此证明任何 Maass 能量估计。

## 4. cutoff 有限载体精确且穷尽

`holomorphicWeights V` 使用

```lean
(Finset.range (⌈V⌉₊ + 1)).filter
  (fun j => |(2 * (j : ℝ) + 2) - 1| ≤ V)
```

`hWeights` 证明它的成员资格与原高度谓词双向等价。关键不是把 cutoff 替换成 `range`，而是由原谓词先推出 `(j:ℝ) ≤ V`，再推出 `j ≤ ⌈V⌉₊`，保证 `range` 穷尽所有原允许权；原谓词仍保留在 filter 中。

因此：

- `≤ V` 的边界被保留，没有改为严格不等式；
- 较大的枚举上界不会添加不满足原 cutoff 的权；
- `V<1` 时原高度最小为 `1`，filter 自动给出空集合；
- 对任意实数 `V` 均适用，不依赖另一个高度近似或数值截断。

`T` 是该有限权集合与每权完整 `BasisIndex` 的 dependent finite sigma。`hmem` 证明原 H 原子属于 `spectralCut (regularHeight t (holomorphicWeight N)) V` 当且仅当其标签属于 `T`。这保证没有漏掉或重复某一权的完整基标签。

## 5. restricted integrability 被真实证明

私有 `holomorphic_cut_integral` 对任意实值函数 `F` 同时给出：

1. `F` 对原 H 测度限制到原 cut 后的 `Integrable`；
2. 原受限积分等于 `1/(2*pi)` 乘以全部 retained 权及其完整基的有限和。

证明先令 `F₀ = C.indicator F`。`hOutside` 与 `hInside` 在实际 H 原子上精确描述这个 indicator；有限集合 `T` 支撑了加权范数序列。由有限支撑取得 summability，再用原子测度积分 API 得到 `Integrable F₀ μH`，最后经 `integrable_indicator_iff` 转为所需的受限可积性。

积分身份随后由 indicator 积分、sum-Dirac 积分和有限支撑 `tsum_eq_sum` 推出；`ENNReal.ofReal (1/(2*pi))` 转回实数时显式证明该权非负，并且只得到一个 `1/(2*pi)` 因子。最后用 finite sigma 求和保留每一权的完整基。

这里没有公用 `Integrable`、`MemLp` 或无穷谱 summability 输入，也没有借不可积时 Bochner 积分的默认零值取得空洞比较。可积性来自实际有限原子支撑，不依赖待证 packet 界。

该结论仅涉及受限测度或对应 indicator；它没有宣称未截断全 H packet 能量可积。原 trace 的全权绝对收敛证明及其他连续谱收敛都未被重做或纳入新范围。

## 6. 正号实际桥接与旧定理消费

`holomorphic_positive_packet` 将原 H 原子上的同一有限和

\[
\sum_{n\in J}b_n\,\operatorname{dephase}(1,A,N,n)\,
\operatorname{row}(\ldots,A n)
\]

逐项改写为已接受的实际 `packetMap N j A J b`。频率为 `A*n` 的正性使用原 `A>0` 与 `n>0`，reduced `A=1` 同样处理。没有改变 `J,b`，没有对系数取绝对值或破坏 packet 内的抵消。

公用 `holomorphic_packet_integral_le` 的正号证明先把两侧原 H 积分化为上述精确有限和，再在 `Finset.sum_le_sum` 内逐权明确调用

```lean
holomorphic_formsBasis_packet_le Xi hXi N j
  (S j) (e j) (hOrth j) (hSpan j)
  (f j) (hf j) (ξ j) (hExpand j) (hCoeff j)
  (hCardBasis j) (hCardDilations j)
  A hA hAN (lam j) (hLam j) (hABL j) J b hJ
```

这是真实的证明值消费，不是把上轮结论作为新公用假设。局部 `hsum` 由这些调用构造；公用签名没有 `hShellEnergy` 或目标型全 H 比较。

所有权使用同一个

\[
L=\Xi^2d(N)^3d(A)^2.
\]

把该常数提出有限权和后，再乘原非负测度权 `1/(2*pi)`。没有权数、`V`、`card J` 或完整基维数的新增因子，也没有新最大值路线。除数的 `δ` 吸收与最终 `CR` 未在本轮进行。

## 7. 负号是原行零延拓的直接后果

`holomorphic_negative_packet` 对每个 H 原子证明全部项为零，因为自然数 `A,n` 满足

\[
(-1)\,A\,n\le 0,
\]

原 `row` 在非正频率分支定义为零。该私有化简甚至不需要 `A,n` 严格为正，但公用应用仍保留原正频率范围。

`holomorphic_negative_integral` 用已经证明的 cut 积分身份把原受限积分变成这些零项的有限和。公用负号分支对 `A` 与 `1` 分别使用此结论，两侧均为零。

没有新增全纯负频率谱输入，也没有改写原 row 定义或引入替代行来制造零值。

## 8. 量词、外部输入与原接口边界

`Xi,hXi` 在 `N`、全部权、cutoff 和 packet 参数之前。各权 `S,e,hOrth,hSpan,f,hf,ξ,hExpand` 以及统一系数/基数界均在 `A,J,b,V` 之前。原 `A>0`、`A.Coprime N` 固定后，给出各权的 `lam`、`hLam` 和对所有允许正频率的原未去相位 `hABL`；随后才选择 `J,b`、原 `hJ`、`V` 和 `s=±1`。

每个 `lam j a d` 独立于频率 `n` 和随后选择的 packet。`Xi` 不随权或 cutoff 重新选择。原 ABL 相位、实际 `sieveCoeff`、cusp-one 矩阵及原单位 Petersson 范数完整保留。

这些低层结论仍是显式经典参数；本模块没有构造它们的全 H 来源实例，也没有从签名次序推导一个全局 `Xi` 存在定理。它们不包含目标能量界，不构成新增公理或新的 `RawInput` 合同。原八字段接口保持不变。

`V` 在此条件式有限积分结论中可以是任意实数，故原消费者要求的范围是其直接应用。此技术性一般性不改变原谱族或证明任务范围。

## 9. 私有原应用没有换掉消费者对象

`checked_original_holomorphic_measure_packet` 的命题使用原 `signedRow`，level 写为 `⟨N, NeZero.pos N⟩`，保持原正整数 level 类型；两侧分别使用原 `s*A*n` 与 `s*n` 频率、同一 `dephase`、同一 `J,b` 和同一 `regularHeight` cut。

两侧积分测度均字面展开为原 H 的 `Measure.sum` 加权 Dirac 项。证明调用新公用 `holomorphic_packet_integral_le`，最后只展开 `signedRow`、`holomorphicMeasure` 并整理自然数 `1` 的整数 cast 与乘法单位元。

根节点后续加入的 `row (z := N)` 只是指定已经固定的原 level；reduced 表达式的 `((1 : ℕ) : ℤ)` 与 `Nat.cast_one` 只是对应同一频率的表示收尾。它们没有改变数学输入、谱对象、相位、权或结论。

已通过的生产版本把正频率行桥接改为定向化简 `row`、正频率分支和 `Int.toNat_natCast`，再以 `rfl` 关闭同一原系数的定义等式；数学内容不变。最终私有应用保留完整 `Index N M (HolomorphicIndex N)` 积分变量类型，并在原 `simpa only` 列表中显式加入 `PNat.val`。根节点的 `pp.all` 差异定位确认，必要收尾是正整数 level `⟨N, NeZero.pos N⟩` 的自然数 projection 化简，不是测度更换实例。本审查员已复读最终证明并核对源码哈希；先前针对隐藏测度实例的诊断猜测不作为最终原因。原字面测度身份通过定义展开完成，没有添加测度相等或能量相等前提。

实际 value 依赖现已获得根节点机器回执：独立 Python 确认 23 条所需 value-only 路径，覆盖 6 个新证明、4 个实际定义和 13 个既有供应；`HolomorphicIndex` 与原 `signedRow` 两个可选 alias 也实际 value 可达。由私有原应用到新积分 theorem、再到上轮同权完整基 theorem 的源码消费关系已有实际 value 路径核验支持。

## 10. 保留 OPEN 的全局义务与计数

本轮声明是 canonical family 上原 H summand 的条件式完整 cutoff 比较。它不等于完整 H 经典数据已实例化，也不能单独提供 `regularPacket_of_discrete` 消费的 M+H 整体输入。

仍需保留：原全 H 分解与 Hecke/ABL 数据的实际来源实例、原两 cusp trace 规范及全谱同族绑定、Maass 部分、M+H 合并、严格正 `δ` 下的除数吸收与最终统一 `CR`、完整原八字段结构及 F041/F043、`hUpper`、S1 等原根义务。

S04、S2、外部谱定理本体和数值覆盖没有在本轮扩入。定义、有限 carrier、受限可积性、两个符号及私有原应用共同服务于同一个必要测度汇总祖先，不分别重复计为完整公式或覆盖增量。
