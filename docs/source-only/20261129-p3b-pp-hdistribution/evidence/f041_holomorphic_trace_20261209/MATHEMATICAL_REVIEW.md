# 原 canonical H trace 原子规范化：独立数学审查

基线：`768f10dc36e35f867126a65f79ebd53581226883`。
审查对象为 [AtomNormalization.lean.part](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/AtomNormalization.lean.part)、[FullTraceSum.lean.part](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/FullTraceSum.lean.part)、[HolomorphicTraceApplicationCheck.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/HolomorphicTraceApplicationCheck.lean) 与更新后的 [ADMISSION.md](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/ADMISSION.md)，并对照此前已核的原 `regularAtom`、canonical H 行、`sieveCoeff_eq_scaled_R`、`holWeight`、`basisTerm` 和 `holomorphic_absolute` 定义／类型。

**结论：上述三个候选的数学静态审查 PASS。** 没有发现 scale/Gamma、原 `1/(2π)`、cusp 与频率次序、复共轭、一般整数符号分支、同族 full-label 绝对重排或原消费者接合的实质错误。新求和候选已完成此前原子片段单独尚未覆盖的一般整数正 mark 适配、全标签可和与 tsum 身份；私有应用真实使用这两项构造原 `sourceTrace`，再调用原 `termwise_trace`。原 M、连续项和完整 native 几何 trace 等式仍为显式输入。

本审查没有运行 Lean、内核检查或缓存恢复。以下数学结论不是编译回执，不把候选声明自行计为新增已验收公式。第 8 节另行记录本次更新收到的根节点机器阶段，不将缓存准入或部分 strict PASS 扩大为整个新目标验收。

## 1. 实际对象与原标签保持一致

候选直接使用上轮已接受的：

```lean
HolomorphicIndex N := Σ j : ℕ, BasisIndex N (j+1)
holomorphicWeight N v := 2*v.1+2
holomorphicRow N one v n
```

每个 `v=(j,i)` 的两个 observing row 都作用于同一个实际
`formsBasis N (j+1) i`。`originalFrame true = cuspOneMatrix`，
`originalFrame false = 1`。没有更换基、只取某个 oldspace、使用自由行族或加入 `hRowsMatch`。

候选的参数 `t`、`RM` 仍是原 `regularAtom` 的 Maass 部分参数；在 `.inr (.inl v)` 的 H 分支不影响等式。由 `⟨N, NeZero.pos N⟩` 传入原正整数 level，维持同一实际 level，未引入另一个谱空间。

原子本身没有 packet 的 `dephase`。片段也没有额外乘入 `e(-m/N)`，因此没有把上轮 S03 的 packet 去相位重复计入 trace。

## 2. scale 与 Gamma 的计算正确

记 `k=2j+2`、`u=4π`。原 printed 因子为

\[
c_j=\sqrt{\frac{(2j+1)!}{u^{2j+1}}},
\]

而当前 `sieveCoeff_eq_scaled_R` 在正频率给出

\[
\mathrm{sieveCoeff}_{N,j+1,g}(n)
=u^{j+1}\mathrm{frameR}_{N,j+1,g}(n).
\]

候选因此定义真实行的乘子

\[
\alpha_j=c_j u^{j+1}
=\mathrm{holomorphicTraceScale}(j).
\]

由于 `u>0`，根号内非负，分母非零；于是

\[
\begin{aligned}
\alpha_j^2
&=\frac{(2j+1)!}{u^{2j+1}}\,u^{2j+2}\\
&=u(2j+1)!\\
&=4\pi\,\Gamma(2j+2).
\end{aligned}
\]

`holomorphic_trace_scale_sq` 的 `hfac`、`hden`、幂指数等式和
`Real.Gamma_nat_eq_factorial (2*j+1)` 正好分别支付这几个步骤。这里应为 **`Γ(k)`**，不是 `Γ(k−1)`；候选选取正确。`basis_mass` 中出现的其他 Gamma 权不能替换本原子规范。

没有遗漏权二 `j=0`：此时 `α₀²=4πΓ(2)=4π`，原权仍为 `k=2`，Bessel moment 阶数为 `1`，所有分母及 Gamma 自然数值正常；无须添加 `j>0`。

该计算是短标量恒等式。它复用历史已审 `scale_sq` 的必要计算，而没有导入历史 PrintedHolomorphicRegularNorm 的一般筛链，符合准入范围。

## 3. 两个 observing row 的归一化正确

`holomorphic_trace_row_scaled` 保留任意 `one : Bool`，给出

\[
P_{\mathrm{one}}(n)=\alpha_j R_{\mathrm{one}}(n),\qquad
P_{\infty}(n)=\alpha_j R_{\infty}(n).
\]

它直接对当前 `holomorphicRow` 展开后调用已有
`sieveCoeff_eq_scaled_R`，没有重新假定 Fourier 识别。
该供应需要 `n>0`；候选显式保留 `hn`，在正原子中分别用 `hm` 与 `hn` 支付两次调用，没有擅自把该换算扩展到零频率。

`α_j` 是实数，因此复共轭下

\[
\overline{\alpha_j R_\infty(n)}
=\alpha_j\,\overline{R_\infty(n)}.
\]

候选的 `map_mul` 与 `Complex.conj_ofReal` 对应这一等式。不需要额外假设 `α_j=1`，也没有将它错误替换成单次乘子；两个 printed 行合起来提供 `α_j²`。

此处仅改变 Fourier 系数的字面规范因子，没有重标定 Petersson 内积或重归一化基向量。

## 4. 原 `1/(2π)` 与正号原子逐项核对

正号原 H multiplier 是

\[
2i^k\operatorname{moment}_{k-1}(\Phi),
\qquad \Phi=\mathrm{spectralTest}(\ell,Y).
\]

原 trace 原子先取 cusp-one 的物理 mark，再取 infinity 的自然频率共轭：

\[
G_H=2i^k\operatorname{moment}_{k-1}(\Phi)
\,P_{\mathrm{one}}(m)\overline{P_\infty(n)}.
\]

候选明确证明的实数标量关系是

\[
\frac1{2\pi}\,2\alpha_j^2
=\frac1{2\pi}\,2(4\pi\Gamma(k))
=4\Gamma(k).
\]

所以包括原 H 原子测度权之后，左侧为

\[
\frac1{2\pi}G_H
=4\Gamma(k)i^k\operatorname{moment}_{k-1}(\Phi)
\,\overline{R_\infty(n)}R_{\mathrm{one}}(m).
\]

当前源码给出

```lean
holWeight j Φ = 4 * I^(2*(j+1)) * moment (2*j+1) Φ
```

以及

```lean
basisTerm N n m Φ j i =
  (Real.Gamma (2*((j+1:ℕ):ℝ)) : ℂ) * holWeight j Φ *
    (conj (frameR ... (formsBasis ... i) 1 n) *
      frameR ... (formsBasis ... i) cuspOneMatrix m)
```

通过 `k=2j+2` 与 `k-1=2j+1` 后，这就是候选结论的右侧。没有多余或缺失的 `2`、`4`、`π`，也没有应该额外保留的 `(k-1)` 因子。

频率顺序与共轭位置均正确：

| 项目 | 原 `regularAtom` | 候选 `basisTerm` |
|---|---|---|
| 物理正 mark `m` | `row ... true ... (m:ℤ)` | 第二个自然频率参数，`frameR ... cuspOneMatrix m`。 |
| 自然频率 `n` | `conj (row ... false ... (n:ℤ))` | 第一个自然频率参数，`conj (frameR ... 1 n)`。 |
| 基标签 | 同一 `v=(j,i)` | 同一 `formsBasis N (j+1) i`。 |
| 谱权 | 原外部 `1/(2π)` 仅乘一次 | 已吸收到 `Γ(k)*holWeight`。 |

因此 `basisTerm N n m` 的次序正确；改成 `N m n` 或把共轭移到 cusp-one 行都会改变原目标，当前片段没有这些错误。

## 5. 符号 mask 与一般整数 mark 的接合正确

`holomorphic_trace_atom_negative` 使用原
`decide (m<0)`，在 `hm : m<0` 下令 H multiplier 的 `opposite` 分支为零。因此原子确为零。这个证明不需要定义负频率 holomorphic 系数，不会把 `m.natAbs` 的正频率谱误当成负号 H 贡献。

该零值对任意自然 `n` 和实数 `Y` 都由定义成立；原 `sourceTrace` 使用的 `n>0`、`Y>0` 当然包含其中。正原子的规范化本身也只是同一个 `spectralTest ell Y` 的代数恒等式，所以片段没有要求 `Y>0` 并非漏掉一个解析收敛前提。真正全权绝对可和应用仍须使用原 `Y>0`。

正原子声明的物理 mark 参数为 `m : ℕ`、`hm : 0<m`，并把 `opposite` 明确设为 `false`。新 `holomorphic_trace_sum` 则准确回到原 `m : ℤ`、`m≠0`，按整数的两个构造分支处理：

1. `Int.ofNat a`：由原 `hm` 排除 `a=0`，得到 `ha : 0<a`。`hneg` 将原 `decide((a:ℤ)<0)` 化为 `false`，因此 `hAtom` 实际调用正原子定理。此分支 `m.natAbs=a`，回到原整数的 cast 与 RHS `holSpectrum N n m.natAbs` 一致。
2. `Int.negSucc a`：该 mark 严格为负。`hZero` 实际调用负原子定理，得到所有原 H 项为零；统一结果的 `if 0<m` 分支同时为假。

这两个分支覆盖原任意非零整数 mark。候选没有要求物理 mark 仅为 `±1`，也没有把负 mark 的绝对值正谱作为其 H 贡献。统一 RHS 写成 `if 0<m then holSpectrum ... else 0`，与原 `decide(m<0)` 的选择在原 `m≠0` 范围内一致。

## 6. full-label weighted norm 与复数 tsum 的推导正确

设 `w=1/(2π)`，`G` 为原 `regularAtom`，其两 H 行已固定为同一 canonical `holomorphicRow`。正号分支的 `hAtom` 是

\[
(w:\mathbb C)\,G_H(v)=\mathrm{basisTerm}_v.
\]

候选先由 `w≥0` 对此取复范数，得到

\[
w\,\|G_H(v)\|=\|\mathrm{basisTerm}_v\|.
\]

这是原 `sourceTrace` 的 **weighted norm**，不是 `w²`、平方范数或对 packet 的另一种归一化。`hNorm` 中的 `norm_mul`、`Complex.norm_real`、`abs_of_nonneg hw` 正好支付这一步。

随后调用

```lean
holomorphic_absolute N n a hn ha ell hY
```

得到的是同一个
`HolomorphicIndex N = Σ j, BasisIndex N (j+1)`
上的逐标签 `Summable ‖basisTerm‖`。两正自然频率与原正 scale `Y` 的条件均明确提供，没有使用每个权重组和的范数来代替逐项绝对可和。

由 `hAbs.congr` 得到原 H weighted-norm 可和；由 `hAbs.of_norm` 得到复数 `basisTerm` 族本身可和。候选只在此后使用 `hSum.tsum_sigma`，再对每个已有有限 `BasisIndex` 使用 `tsum_fintype`，恰好展开成现有 `holSpectrum` 的定义：

\[
\sum_{v:\Sigma j,\mathrm{BasisIndex}(N,j+1)}\mathrm{basisTerm}_v
=\sum_j\sum_i\mathrm{basisTerm}_{j,i}
=\mathrm{holSpectrum}(N,n,a,\Phi).
\]

重排前提已由完整标签的范数绝对可和提供，没有用定义中非可和 `tsum` 的默认值来伪造等式，也没有从有限 cutoff 结果未经收敛论证就令 cutoff 趋于无穷。

负号分支中原项恒零，weighted-norm 可和与 weighted complex tsum 零值分别由零函数可和和 `tsum_zero` 给出；没有额外负频率解析输入。

该生产主定理没有 `hSource`、几何 trace、H 可和性或目标谱和等式前提。上述两项均是真实推导。

## 7. 私有原消费者应用与外部输入边界

两个公开原子结论没有接受目标能量界、`hSource`、全 trace、自由行相等、额外可和性或新的外部公理。使用的只有当前实际对象、原频率正性，以及既有 Fourier 规范和 Gamma 的自然数值。

原子身份不涉及 ABL、oldspace 展开、互素 packet、`Xi` 或统一 `CR`。这些属于其他原输入，未被片段改写或隐含关闭。

私有 `checked_original_holomorphic_trace` 实际接受的剩余原输入为：

- 同一 `G(.inl v)`、原 `1/cosh(πt)` 权的 Maass 范数可和。
- 原 `nativeContinuous b ell Y m n` 对每个实际 `Parameters N` cusp 可积。
- 原 native 几何 trace 等式，其 H 项写为已定位的正号 `holSpectrum N n m.natAbs`／负号零，Maass 项仍是同一 `G`，连续系数保持原 **`1/(4π)`**，异常项保持原 `exceptionalSum`。

`hGeometry` 没有被伪装成已证明结论。它是原全谱外部几何恒等式在现有 H 规范下的输入，H 表达式之间的转换由新的公开定理证明；它与私有应用最后的 regularMeasure 积分结论并非字面相同的目标假设。

私有证明确实取得 `⟨hHolNorm,hHolSum⟩`，用 `hHolSum` 重写原 `sourceTrace` 的 H 复数和，并以 `hMaass,hHolNorm,hContinuous` 填入原三个收敛子句。随后调用原 `termwise_trace`，传入相同 level、`m≠0`、`n>0` 和实际 canonical H 数据。

因此最近的真实消费者是原 `sourceTrace` 构造与 `termwise_trace`；当前私有应用没有调用 `actual_packet_trace` 或完整 F041 根，不应据此记录那些根已经关闭。

仍显式保留的 Maass、连续和完整 native 几何输入，不是新建外部定理本体任务。完整经典实例、H 的其他原输入、最终统一 `CR`、完整 S03／F041 等仍不由本轮关闭。准入文件对此的限定准确。

## 8. 缓存准入与当前机器阶段

候选的数学步骤与目标吻合，但本审查没有执行 tactics、coercion、局部实例及 import 的 Lean 验证。实际运行由 root 负责，数学静态 PASS 与机器回执分开记录。

此前依赖恢复成本未确定的阶段已经结束，不能再把“三个旧模块或未知闭包”表述为当前事实。更新的准入与 [CACHE_RECOVERY_BINDINGS.json](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-trace-20261209/CACHE_RECOVERY_BINDINGS.json) 固定了：

- **26 个**选定历史实际 `.olean`，总 **11,673,464 字节**。
- 当前源码身份核对无不匹配，依赖边界 `missing=[]`。该文件的源码核对计数为 `matching_source_count=29`、`nonmatching_count=0`；这是源码检查条目数，不应混同于 26 个对象或以下四个恢复模块。
- 保留已接受父缓存原优先级及其 Petersson space/pretrace 对象，不复制整个历史库。
- 必要原字节恢复恰为 **4 个**：`Part3OriginalPeterssonHighStrip`、`Part3OriginalHighStripFourierMass`、`Part3OriginalHolomorphicBasisMass`、`Part3OriginalHolomorphicWeightSum`。它们是已有供应的对象恢复成本，不是四个新的数学祖先。

根节点在静态审查后补记最终机器阶段：四个原字节恢复模块与新生产／私有应用 strict **6/6**，相同六模块独立 leanchecker **6/6**；26 个历史对象逐模块 direct leanchecker **26/26**。最终新源哈希分别为 `23325f28315c844768458dc364a15ad90bbf48336d24b5021b66ccdeaeee4b74` 和 `49fd21b060c2cd536d69a559aefeddf628b7002408330bca7ace4d1e5e92e5b8`。

原整数构造器接口按缩小诊断结果显式规范化；最终采用当前 `Int.ofNat_eq_natCast`，并移除已无目标的 tactic。没有修改上述数学命题、原输入或四份既有源码。最终完整 type/value 闭包 **82,131** 声明、项目 **1,535** 声明／**152** 模块，未解析 0、标准三公理；**18** 条必需 value-only 路径与 **5** 条观察项实际路径均由独立 Python 图重建通过，**35** 项既有供应源／对象身份全部匹配。

这些结果来自根节点实际回执，不是静态审查推断。真实对象归档与 fresh restore 的最终结果另见 `archive-summary.json` 和 `restore-record.json`；不得由静态或编译 PASS 代填这些记录。

## 9. 审查结论

三个候选共同正确实现了原同一 H 标签、同一两个 frame、同一 Fourier 行上的逐原子规范化、原所有非零整数 mark 的 full-label weighted-norm 可和与复数谱和身份，以及继续保留其余原输入的 `sourceTrace → termwise_trace` 应用。实质数学审查通过。

当前数学与消费门槛已经由实际回执支付；交付继续按固定对象清单归档和恢复，不再扩大源码检索、谱族、输入接口或证明范围。

本审查自身未执行编译、内核或缓存恢复，不独立增加必要祖先验收计数；root 的实际回执另行归档。完整 H 经典实例、Maass、最终统一 `CR`、完整 S03/F041/F043/hUpper/S1 及数值覆盖增量仍为 **0**。不应把四个旧源恢复或多个内部 helper 另计为新的数学闭合。
