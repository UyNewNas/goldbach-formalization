# 原 S03 剩余 Maass packet：六源有界复用核对

日期：2026-12-09。

当前基线：`65b04d3f9cbd0ac8997a727aa02c3b760a91864b`。
范围严格限于主线 B 原 S03 `hDiscretePacket` 中的 Maass 部分；此前连续 packet
已接受。本次没有修改证明、运行编译、恢复依赖树或新增假设。

**结论：本次 6 个直接相关源未提供可直接供应原 Maass packet 的原谱绑定。
没有找到值得立即实现且能被原消费者实际使用的新小引理；在此停止。**

## 1. 原消费者和实际目标

目标仍是 `ContinuousPacketApplicationCheck.lean` 中的原
`hDiscretePacket`：任意正层级 `z`、`s = ±1`、`V ≥ 1`、`A > 0`、
`A.Coprime z.val`，任意同一个有限 `J` 与系数 `b`，满足
`n ∈ J → 0 < n ∧ n.Coprime A`，要求

\[
\int_{C_V}\left|\sum_{n\in J}b_n e(-sAn/z)R_{v,1}(sAn)\right|^2\,d\mu_D(v)
\le C_R(zA)^\delta A^{7/32}
\int_{C_V}\left|\sum_{n\in J}b_n e(-sn/z)R_{v,1}(sn)\right|^2\,d\mu_D(v).
\]

这里 `C_V = spectralCut (regularHeight t khol) V`；`μD` 是原
`regularDiscreteMeasure`，同时包含 Maass 和全纯两项。本子任务只核 Maass
供应者，不把两个分量混同，不把已接受的连续结果重新计算为新进展。

实际消费链没有改变：

```text
hDiscretePacket
→ regularPacket_of_discrete（加上已证明的完整连续分量）
→ 原 ClassicalInputs.regularPacket
→ checked_f041_from_discrete_packet_and_classical_bounds
→ f041RestrictedMedium_of_classical_spectral_inputs
```

## 2. 已读六源与内容身份

| 源 | Git blob | 实际供应范围 |
|---|---|---|
| `MaassFourierBasisApplicationCheck.lean` | `dff20e88dfd78e1ac7034b8c40008b73eb405253` | 同一原 Hilbert basis/商空间代表的 PDE 推出实际 Fourier 行，再供原 B15；没有 Hecke/newform 绑定 |
| `Part3ActualFrameL2Fourier.lean` | `66c51703b5653026d5b52879ced3ed1de9179729` | `frameFourier` 及原 Poincaré pairing；没有 packet 去因子或特征值界 |
| `Part3ActualCoprimePhysicalHecke.lean` | `3efe3d947a51c8d5cc77e77117ef18430ab086f8` | 原 literal 正高度 Hecke 公式在互素参数处交换 |
| `Part3ActualClassicalHeckeMaass.lean` | `705908c84bf5979c8ec8b22d7ed0b524a0b6c377` | 原 prime Hecke 公式保持 C²、周期性和同一 Maass PDE |
| `Part3ActualHeckeAllFourier.lean` | `f4f3a8ef53991a185faad766d4155c05fabb4d43` | 原 prime Hecke 物理公式的全整数 Fourier 转移 |
| `P0P3PacketPublicAPI.lean` | `af148ed4737ef4b4c71ee18cb9b908e9998682d9` | K/q 核的重构、符号不变性、显式任意 scalar 的线性归一化 |

前两份使用本会话已有本地源。`Part3ActualFrameL2Fourier` 的 blob 与当前
`unchanged-source-index.json` 相符。后四份使用本地历史副本，按原始字节计算
Git blob，均与历史 `codex/yellow-closure-20261110`
`fa22a56829ee880404516a36d498ce27dcb32f92` 的索引完全相符。

后四份文本明确标为 source-only/uncompiled；本次不授予它们编译或接受状态。
没有因为名字中含 Hecke、Maass、Packet 而认定它们证明了目标。

## 3. 精确可复用声明及其缺少的语义

### 3.1 已接受的原 Fourier 行不是 Hecke 谱绑定

`checked_original_b15_from_native_cusp_PDE` 保留原

```lean
basis : HilbertBasis ι ℂ (allFrameCuspSubspace z ...)
U : ι → Gamma0OrbitSpace z → ℂ
hBasis : ∀ r, (basis r : QuotientL2 z) = (hU r).toLp (U r)
```

以及原 C²、周期性、Laplace PDE，再构造与这些同一代表一致的 Fourier 行
`R` 并调用原 B15。它没有证明 `basis r` 是原 Hecke 算子的特征向量，也没有
原 ABL finite oldspace 分解或系数 `ξ_g(d)`。已有 Fourier 归一化不能代替这些
性质。

### 3.2 原 literal Hecke 交换、PDE 保持与全频率转移

以下历史声明是实际函数上的恒等式，而不是占位接口：

- `ActualCoprimePhysicalHecke20261026b.primeHeckeExpression_coprime_commute`
  对原正高度、单位周期函数证明原 `p^(-1/2)` Hecke 表达式的互素交换。
- `ActualClassicalHeckeMaass20261026b.actual_quotient_hecke_classicalMaass`
  在 `p.Prime`、`¬ p ∣ N` 下证明原 descended quotient Hecke 函数保持同一
  原 C²、周期性及 Laplace eigenvalue。
- `ActualHeckeAllFourier20261026b.coefficient_primeHeckeExpression_all`
  给出完整转移式

\[
a_n(T_pu;y)=p^{-1/2}\left(
\mathbf 1_{p\mid n}\,a_{n/p}(u;py)+p\,a_{pn}(u;y/p)\right).
\]

它对原物理函数的连续性、周期性作条件化，没有预设或推出
`T_p U_r = λ_r(p) U_r`。它也没有对任意 coprime `A` 的原 cusp-one 系数
给出 eigenrelation，更没有 `7/64` 特征值界。

因此这些文件虽然有真实可复用的下层数学内容，仍不能靠参数代入直接完成
当前原 `RM` 的 packet。恢复它们的整条 Hecke/谱论依赖也不是当前允许的小型
稿内应用工作。

### 3.3 P0 packet 公共 API 不提供缺失的谱规范

`P0P3PacketPublicAPI.lean` 的 scalar `c` 是显式给定的任意复数。
`scalar_commonHeight_modeIntegral_norm_sq` 等定理只把该 scalar 传过原 K/q
积分与有限 packet；它没有把 `c` 识别为原谱归一化，没有给出 Hecke eigenvalue
或谱不等式。其源注释也明确说明这一边界。不能把 `c` 任意设成目标需要的值，
再把所得恒等式视作缺失的谱规范供应者。

## 4. 精确阻塞：同一原谱数据的 oldspace/Hecke 绑定

尚缺的不是原互素算术，而是以下同一数据的实际绑定：

1. 原 `M z` / Hilbert basis / `RM z` 与已登记 ABL 的有限 oldform packet
   之间的识别，或同等的原 Hecke 谱基识别。
2. 在该同一 cusp-one Fourier 规范下，对原合法 dilation 的逐系数事实

   \[
   e(-sAn/z)R_{f_d,1}(sAn)
   =\lambda_{f,d}(A)e(-sn/z)R_{f_d,1}(sn).
   \]

3. 原正交 oldspace 展开、规范化和已登记的统一特征值/旧形式系数界，足以
   对任意同一个有限 `J,b` 比较整体范数，并保留原 `1/cosh(πt)` 权及 cutoff。

目前六源没有这个完整可调用接口或它在原数据上的实际值。仅有 Hecke 交换和
PDE 保持并不自动提供上述谱基识别；原 Fourier 行存在也不自动提供 Hecke
eigenrelation。

当前目标已经提供 `A.Coprime z.val` 和 `n.Coprime A`。
合法 `e ∣ z.val` 所需 `A.Coprime e` 可直接由前者得到；ABL 中相应 `K = 1`
的算术支付不构成一个尚未完成且可独立推动原消费者的新缺口。
`OriginalRowOldformArithmetic` 由另一子任务核对，本子任务没有重复读取。

不能通过新增 `hHeckeEigen`、`hOldspace`、`hPacketBound` 或改名的谱范数假设
来把缺口包装为已证；也不能改选一套替代谱族绕过原代表与原 Fourier 行。
若要继续，应先定位已登记 ABL/原谱分解的现成 Lean 供应者及其真实绑定，而非
在本轮重新证明 ABL、Kim–Sarnak 或谱分解本体。

## 5. 本次状态

六源预算已用完；无新的可验收证明候选。未运行远端命令或编译器，未修改原
结构、消费者、假设或状态。原 Maass packet、全纯 packet、完整 S03/F041、
F043、hUpper 和 S1 均保持原开放状态。已接受的连续 packet 不受影响。
