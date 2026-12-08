# 原 canonical H 行与 holSpectrum：归一化及全族 trace 准入审查

基线：`768f10dc36e35f867126a65f79ebd53581226883`。范围：主线 B，同一 canonical H printed 行与原 `regularAtom`、`holSpectrum` 的实际全族绑定。

## 1. 准入结论

**建议准入，限于一个必要稿内归一化 / 全族 H 身份祖先。** 原 H 标签、整数权及两 cusp printed 行已经定义；当前需要证明它们在原 trace 原子上的字面规范与既有 `basisTerm` 相同，再由现成全 sigma 绝对收敛供应证明原 H 的 weighted-norm summability 和完整 weighted tsum 身份。

该主命题不得接收 `sourceTrace`、完整 `hTrace`、新的全谱经典实例、待证 H 身份或待证 H summability。原 `holomorphic_absolute` 已提供所需收敛，直接复用即可；无需 `hTest`、`hSieve`、新的衰减估计或重新证明外部 Petersson 定理。

本次只做有界准入审查，新增 Lean 证明、编译、独立 kernel、完整 F 公式、S1 闭合和 coverage 均为 **0**。以后完成本目标，也不能据此关闭完整 sourceTrace、Maass / continuous / exceptional 的剩余绑定或原八字段实例。

## 2. 来源与有界读取

复用依据：

- `/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/accepted/H_BINDING_REUSE_REVIEW.md` 第 5 节；
- 已接受的 `Part3ActualHolomorphicPacketMeasure.lean` 中 `HolomorphicIndex`、`holomorphicWeight`、`holomorphicRow`；
- 既有本地 `P3BM001ActualSquareE2W4DrappeauSignedTrace.lean` 中原 `regularMeasure`、`row`、`multiplier`、`regularAtom`、`sourceTrace` 与 `termwise_trace`。

按本轮预算保守计，额外直接源为 **2 / 2**：现成 local WeightedPetersson ref，以及按当前索引精确获取的 B15 positive consumer。没有继续展开新的依赖或历史谱论。

| 源 | 身份与核对方式 |
| --- | --- |
| `/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/refs/Part3OriginalWeightedPetersson.lean` | 本地重算 blob `f1415b3121fc7b9f760af2d5bc2ee343fc759596`，与当前索引一致；SHA-256 `243760877254aa65cbb286c2015b9bede4fc8fa026dbbc46d2038aaf59182fde`。 |
| `/workspace/scratch/acc6aae0afc9/b-holomorphic-measure-20261209/accepted/src/ImbalancedChen/Part3ActualHolomorphicPacketMeasure.lean` | 本地重算 blob `61e87ad47a5bee5bafbca628df41197dbe5d392c`，与当前索引一致；SHA-256 `c16ef5e8332a0c94ea836983d828cdcf65b774df38337939236f3b4f96214882`。 |
| `/workspace/scratch/acc6aae0afc9/b-review/ImbalancedChen/P3BM001ActualSquareE2W4DrappeauSignedTrace.lean` | 本地重算 blob `fcd1b015e6ca2bfed6361dead6adca27e8a36ced`，与当前索引一致；SHA-256 `4f32fc86bd2ee7e27b62c199fab32be5eccd80a7890ca1fcd81f9620fcddad0c`。 |
| 当前 `P3BM001ActualSquareE2W4B15PositiveHolomorphic.lean` | 按本轮索引 blob `2ea46d54f47ef8e3eb9b90eb1dc54028d7b9a595` 精确获取；本次仅在工具返回内容中读取，未写生产。 |

索引为 `/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/current-source-index.json`。以上是源身份与数学检查，不是新编译验收。

根节点已定位 WeightedPetersson / ProjectionMarks 的既有归档对象，但父 overlay 未包含它们；WeightSum 的对象仍待核对和补齐。复用源码中的数学供应已经存在，不等于当前工作环境已具有全部可用对象。旧源回执、必要少量依赖及恢复成本由根节点另行核定，本审查不预填恢复或编译通过。

若根节点不采用完整 WeightSum 链的恢复，本轮只保留已经写入 `AtomNormalization.lean.part` 的必要逐原子实际身份候选；不能把该原子等式计为完整 H summability 或 tsum 绑定已经完成。该片段未在本审查中编译。

## 3. 必须冻结的符号、cusp 次序与权

原定义为

```lean
regularAtom ... opposite ell Y m n v =
  multiplier ... opposite ell Y v * row ... true v m *
    conj (row ... false v (n : ℤ))
```

因此物理 mark `m : ℤ` 属于 **true / cusp-one** 行；自然频率 `n : ℕ` 属于 **false / infinity** 行，并被共轭。对实际 H 标签 `v=(j,i)`，整数权是 `k=2*j+2`。

原 H multiplier 是

\[
\begin{cases}
0,&\mathrm{opposite}=\mathrm{true},\\
2i^k\operatorname{moment}_{k-1}(\Phi),&\mathrm{opposite}=\mathrm{false},
\end{cases}
\qquad \Phi=\operatorname{spectralTest}(\ell,Y).
\]

原 sourceTrace 取 `opposite = decide (m < 0)`。这一判断必须由实际 mark 的符号决定，不能直接替换成外围的某个 `negativeM` 标签；实际 B15 正号声明也通过其原 sign 条件证明物理 mark 为正。

`WeightedPetersson.basisTerm N p h Φ j i` 的系数次序是

\[
\Gamma(2j+2)\,\operatorname{holWeight}_j(\Phi)\,
\overline{R_{\infty}(p)}R_{\mathrm{one}}(h).
\]

所以原 H 原子在正 mark 下对应 **`basisTerm N n m.natAbs Φ j i`**。交换 `n` 和 `m.natAbs`、改为共轭 cusp-one 行、或者共轭整个原子，都不是本次允许的身份。

原 `regularAtom` 自身没有 packet 的 `dephase`。B15 HasSum 中的外层 `phase (-(h:ℝ)/z)` 必须留在其原位置，不能移入 `basisTerm` 或用 oldspace ABL 去相位关系替换本轮规范化。

## 4. scalar normalization 的逐项核对

令

\[
c_j=\sqrt{\frac{(2j+1)!}{(4\pi)^{2j+1}}},\qquad
\alpha_j=c_j(4\pi)^{j+1},\qquad k=2j+2.
\]

对正自然频率，已接受 `sieveCoeff_eq_scaled_R` 在两个原 frame 上分别给出

\[
P_{\infty}(n)=\alpha_jR_{\infty}(n),\qquad
P_{\mathrm{one}}(h)=\alpha_jR_{\mathrm{one}}(h).
\]

`α_j` 是实标量，故共轭 infinity printed 行不会产生额外相位。所需标量恒等式为

\[
\alpha_j^2
=\frac{(2j+1)!}{(4\pi)^{2j+1}}(4\pi)^{2j+2}
=4\pi\,(2j+1)!
=4\pi\Gamma(k).
\]

这里应使用平方根平方、`4*pi>0`、自然数幂以及 `Gamma_nat_eq_factorial` 等现成代数事实；不是新 Petersson 定理。Gamma 的自变量是 **`k`**，不能错写为 `k-1`。

结合原测度权及 H multiplier，得到

\[
\begin{aligned}
\frac1{2\pi}\,[2i^k\operatorname{moment}_{k-1}(\Phi)]
 P_{\mathrm{one}}(h)\overline{P_{\infty}(n)}
&=4\Gamma(k)i^k\operatorname{moment}_{k-1}(\Phi)
 \overline{R_{\infty}(n)}R_{\mathrm{one}}(h)\\
&=\operatorname{basisTerm}(N,n,h,\Phi,j,i),
\end{aligned}
\]

因为原 `holWeight j Φ = 4 * I^(2*(j+1)) * moment (2*j+1) Φ`。因子 `2`、`4`、`4*pi` 与 `1/(2*pi)` 均已逐项核对，没有剩余常数。旧 `weighted_basis` 可作同权规范的来源核对；点态原子身份本身只需这些定义与标量代数。

## 5. 最小精确主命题

取 `N : ℕ`、`[NeZero N]`，原 `ell : D4 → ℤ`、`Y>0`、非零物理 mark `m : ℤ`、正自然频率 `n : ℕ`。令

\[
H_N=\operatorname{HolomorphicIndex}(N),\quad
w=1/(2\pi),\quad\Phi=\operatorname{spectralTest}(\ell,Y),
\]

并使用同一个原 ambient `Index N M H_N`：

```lean
let G := regularAtom (z := ⟨N, NeZero.pos N⟩)
  t (holomorphicWeight N) RM (holomorphicRow N)
  (decide (m < 0)) ell Y m n
```

应交付的主结论恰为

```lean
Summable (fun v : HolomorphicIndex N =>
  (1 / (2 * Real.pi)) * ‖G (.inr (.inl v))‖) ∧
  (∑' v : HolomorphicIndex N,
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * G (.inr (.inl v))) =
    if 0 < m then
      holSpectrum N n m.natAbs (spectralTest ell Y)
    else 0
```

这里 `t,RM` 可以保留为原 ambient M 数据；H 原子的值不取用它们。这不是对任意替代 H 行的断言：`H_N`、`holomorphicWeight`、两个 `holomorphicRow` 均固定为现有实际对象。

主命题不需要 `Xi`、oldspace 分解、Hecke 因子、packet `J,b` 或新的经典结构实例。它处理的是已经存在的实际完整基的两频率 trace，而不是重做 S03 去因子比较。也不需要把纯 H 全积分另列为新的任务；原消费者已具备 sum-Dirac 积分转换。

## 6. 全族收敛与正负号推导

正 mark 下，先证明第 4 节逐原子等式，再取范数。由于 `w>0`，原 H weighted-norm 项恰等于同一 `basisTerm` 的范数。用既有

```lean
OriginalHolomorphicWeightSum20261112.holomorphic_absolute
  N n m.natAbs hn hmAbs ell hY
```

对完整 `Σ j, BasisIndex N (j+1)` 的 norm-summability，直接支付主命题第一项。复数项的 summability随之取得，再合法地把 sigma tsum 改写为外层权 tsum 与内层完整有限基和，结果就是既有 `holSpectrum`。

不能只用未附收敛的形式 `tsum` 重排而把默认值当作真实谱和；全族收敛在本轮应实际消费现成 theorem 的证明值。

负 mark 下，原 `opposite=true` 已令 H multiplier 为零，且原 H 行在负频率也为零；因此全部 H 原子、weighted norm 和 weighted tsum 都为零。原 sourceTrace 排除了 `m=0`；无需为本轮扩展零 mark 的整个 trace 定义域。

这一方法不假设新的无限谱收敛，也不重证旧 `holomorphic_absolute` 或其 Petersson 来源。

## 7. 真实消费者及可接受的私有应用

### 7.1 原 sourceTrace / termwise_trace 链

`sourceTrace` 的第二个合取项正是主命题给出的 H weighted-norm `Summable`。其完整 geometry 等式中的 H weighted tsum也正是主命题的第二项。

因此私有应用可固定本轮 canonical H tuple，明确保留原尚未支付的：

- Maass weighted-norm summability；
- 原各连续 cusp 的 `nativeContinuous` 可积性；
- 使用同一实际 `holSpectrum` 正号项 / 负号零项的原 native geometry trace 等式，以及原 exceptional 数据。

在证明内用新主命题取得 H summability 和 H 身份，构造原 `sourceTrace` 所需的相应合取，再调用既有 `termwise_trace`。这是真实消费 H 供应的适配，前提是**主命题自身完全不接收这些剩余 full-trace 条件**，且私有应用明确把 native geometry 等式标记为原剩余输入、未在本轮证明。

禁止直接把完整 `sourceTrace` 或含原 H weighted tsum 的完整 `hTrace` 重新作为输入后声称支付了 H。也不得把上面仍显式保留的 native geometry 等式报告为已证明。后续 `actual_packet_trace` 和原 F041 消费者依然需要其他原全谱条件。

### 7.2 B15 正号几何消费者

本轮精确读取的现成声明为

```lean
ImbalancedChen.Part3.M001.
  f041ActualBeta_signedPoissonBlock_hasSum_positiveHolomorphic
```

它已经把实际正号 Poisson block 写为一个 HasSum，逐物理 pair 包含

```lean
holSpectrum q.2 n h.natAbs Φ
  + original_collision
  + ∑' d, modulusTerm original_residual q.2 n h d
```

证明内从原 carrier 和 sign 条件实际得到 `0<h`、`0<n`、`0<Y₀`。新 H 身份可在该既有 HasSum 中逐项替换 `holSpectrum` 为 canonical H 的原 weighted `regularAtom` tsum，保持所有外层 Fourier 系数、`phase(-h/z)`、collision 和 residual。该替换只需现成 HasSum 的函数逐项相等，不增加 fulltrace 前提。

**该 B15 声明不能直接供应完整原 hTrace。** 原 collision 与 residual 仍明确存在，且它没有给出 Maass、continuous、exceptional 的剩余统一识别。把这条消费路径记录为可用的真实正号消费者是准确的；将其报告为 fulltrace 已闭合则越界。

本轮已选择生产 full-H 主命题与私有 `termwise_trace` 局部应用，不创建或编译 B15 wrapper。B15 路径仅记录另一个确实存在的实际几何消费位置，不增加本轮目标。

## 8. 停止信号、剩余义务与计数

以下情况必须保留准确缺口，不能用新前提绕过：

- printed 行与原 `frameR` 的规范桥缺失，却新增自由 `hRowsMatch`；
- 频率顺序、共轭 cusp、符号 mask 或 Γ 自变量对不上；
- 把原子权重复计入，或为了等式修改原 `regularAtom` / `basisTerm`；
- 用主结论形式的 H summability、H tsum 身份或完整 trace 作为公用输入；
- 额外要求重建外部 Petersson 理论或引入新的无限谱估计。

原经典 full-trace geometry 实例、Maass / continuous / exceptional 的实际全谱统一、完整八字段结构、最终 S03 常数与 F041/F043、`hUpper`、S1 等原义务仍 OPEN。全纯 packet 已有的条件式去因子界也不会因本轮 trace 身份自动获得其全部外部 oldspace 参数实例。

这一步只绑定同一已存在 canonical H family 在两条真实消费者中的规范；不引入替代谱族、不扩大 S2 或 S04、不增加完整 F 公式或数值覆盖。建议按上述最小主命题继续实施。
