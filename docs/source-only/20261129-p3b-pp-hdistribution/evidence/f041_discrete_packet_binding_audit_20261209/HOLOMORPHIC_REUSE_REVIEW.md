# B / 原 S03 剩余全纯 packet：有界复用审查

基线：`65b04d3f9cbd0ac8997a727aa02c3b760a91864b`。历史只读基线：`fa22a56829ee880404516a36d498ce27dcb32f92`。本轮读取 6 个 Lean 源码，并核对既有 `PACKET_APPLICATIONS.md` 范围说明与文件索引；没有编译、远端写、修改 Lean 源码或新增假设。

## 结论

**全纯实际 Petersson 空间、完整正交基和其 Fourier 泛函 Gram 已有源实现，不能把它们重新列为待建的全局谱对象。** 当前源 `basis_mass` 已直接消费 `formsBasis`、`full_basis_product`、`Rvector_evaluates`。历史 printed 规范还提供原实际系数、完整权重索引及原测度下的精确二次型转换。

但本次 6 源没有发现：在这些实际全纯形式上、对任意有限 `J` 和原同一 `b`，将频率 `A*n` 的去相位行压回 `n` 行的 **S03 coprime packet 供应**。名字含 `RegularHolomorphicPacket` 的已读文件证明的是 horizontal Parseval 与 strip mass，属于筛估计方向；它没有该去因子结论。

因此没有可立即提交的“小型 Gram 修补后关闭 holomorphic S03”候选。真实剩余边界是 **原 ABL Lemma 3.1/(3.3) 的实际全纯 oldspace 应用绑定**；本审查没有定位它的可调用 Lean 入口。不得通过新 `hPacket` / Hecke-budget 前提宣称支付，也不应开始重证 ABL、Deligne 或全局谱分解本体。

## 1. 原消费位置

`ContinuousPacketApplicationCheck.lean` 的
`checked_f041_from_discrete_packet_and_classical_bounds` 仍接收 `_hDiscretePacket`。
它对原 `regularDiscreteMeasure` 给出完整 Maass + holomorphic 的比较；不是只对全纯分量的接口。

消费链为：

`hDiscretePacket` → 已验收 `regularPacket_of_discrete` → 原 `ClassicalInputs.regularPacket` → `f041RestrictedMedium_of_classical_spectral_inputs`。

该入口的 `H z`、`khol z`、`RH z` 仍是泛型参数。实际全纯供应必须在它们被绑定到真实形式/系数时消费，不能证明一个仅重复这三个任意参数的 packet 假设。

## 2. 已有的实际供应

### 原 Fourier 系数

`NativeHolomorphicFourierNormalization20261102s.holomorphicRho/holomorphicR` 从 Mathlib 的实际 `qExpansion` 系数定义，且 `gamma0_native_holomorphic_fourier_integral`、`gamma0_native_holomorphic_normalized_hasSum` 已供应原 Gamma0(N) 周期一的物理积分和整个 Fourier 展开。这里不需要补一个“Fourier 形状等于给定系数”的前提。

该文件明确不构造 oldclass，也不证明 Hecke/Deligne 界。它的裸 `holomorphicR` 不能未经权重转换直接代替 printed `RH`。

### 完整 Petersson Gram

`OriginalHolomorphicBasisMass20261112.basis_mass` 是对 `formsBasis N (j+1)` 的完整求和，使用 `full_basis_product` 和实际 `Rvector`。它没有维数损失，但右侧是 `basisCost N m g`，其中含 `exp(4*pi*m)`；这是单频率质量估计，不是任意系数 packet 的 `A→1` 范数比较。

### 原 printed 系数与测度

历史 `PrintedHolomorphicRegularNorm20261123` 定义

\[
\mathrm{Atom}(N)=\sum_{j:\mathbb N}\mathrm{BasisIndex}(N,j+1),
\]

及 `printedCoeff N j one f n`，由实际 `sieveCoeff` 乘固定权重因子得到。
其 `printed_shell_eq` 对同一个任意正频率有限行证明

\[
\frac1{2\pi}\sum_i\left|\sum_{n\in J}a_n\,
 \mathrm{printedCoeff}(N,j,\mathrm{one},e_i,n)\right|^2
 =2\,\mathrm{shell}(N,j,\mathrm{one},J,a,\mathrm{basis}).
\]

`printed_cumulative_eq` 对全部 `k-1≤T` 的完整权重/基向量求和给出同一转换。这是真实规范适配；两边同权重的常数会在 packet 比较中一起消去。

该文件的 `finite_cumulative` 仍是 dyadic spectral sieve：右侧为 `(T^2+L^(1+ε)/N)*C*energy`。不能用它替代 S03 的 reduced packet energy；后者可能因同一行的内部相消而为零。

### Fricke 作用

历史 `OriginalHolomorphicFrickeBasis20261113.frickeEquiv N r` 是原 `Forms N r` 上真正的复线性等距同构，使用未缩放的 Petersson 范数。故“Fricke 是否保持原完整空间与范数”已有源供应。

它不包含 Hecke 特征值、oldspace 分解或 coprime 频率恒等式。精确相位与 q-expansion 的桥还应按已有源复用；不能仅由等距同构推断所需频率乘法关系。

## 3. 原 S03 真正需要的最小应用

固定一个权重 `k=2j+2` 与原 level `N`，在原同一个正交基上，应供应

\[
\sum_i\left|\sum_{n\in J}b_n e(-An/N)R^H_{i,1}(An)\right|^2
\le C_\xi^2 d(N)^3d(A)^2
\sum_i\left|\sum_{n\in J}b_n e(-n/N)R^H_{i,1}(n)\right|^2.
\]

这是原 `PACKET_APPLICATIONS.md` 第 2–4 节已完整核对的全纯特殊化，原外部边界为 ABL Lemma 3.1、(3.3) 及其全纯 `θ=0` 说明。实际应用须将其中的 normalized dilations、oldspace ONB 和系数识别到上述真实 `Forms` / `printedCoeff`，并保留原同一个 `b`；然后固定权重的高度截断及非负 `1/(2π)` 可以直接带过。

**原稿所需 side conditions 已由字段提供：**

* `N>0`、`A>0`、`A.Coprime N`；
* `n∈J → n>0 ∧ n.Coprime A`；
* `J` 任意有限，无 dyadic、squarefree 或 `J.card` 条件。

ABL 中 `Q_f|N`、`d|N/Q_f` 下的 `K=1` 由 `A.Coprime N` 得到。负号全纯行由原 signed extension 为零。这里没有新增 manuscript side condition。

将 `d(N)^3` 统一吸收入 `(N*A)^δ` 需 `δ>0`；原验收文件的具体 `δ=min(1/4,(((σ/280)/8)/(44*(κ+120))))` 在其既有 `σ>0, κ≥0` 下满足。常数必须在 level、权重、基、A、J、b 之前选择。

**可行推进的门槛：**若已登记外部输入存在精确可调用的全纯 ABL raw 入口，则应只做该真实绑定与上述 printed 归一化消费；本次未找到该入口。若不存在，就保持 S03 此分量 OPEN，不能新建包含目标估计的条件记录，也不把任意 Hilbert 空间 Gram 再包装一次当作 terminal delta。

## 4. 精确源身份

源码内容均已重算 Git blob SHA；历史文件不在本次 current unchanged-source 索引中，不能将历史源存在等同于当前编译验收。

| # | 读取的 Lean 源码 | 来源 / blob |
|---|---|---|
| 1 | `evidence/f041_continuous_packet_20261208/ContinuousPacketApplicationCheck.lean` | 本地已验收入口；blob `42700ae78c9276f536a99d38703ae71f3b2cdf5f` |
| 2 | `Part3NativeHolomorphicFourierNormalization.lean` | 当前 HEAD；`c75f3be3c7b83c68c406aa022ed79272b00806c8` |
| 3 | `Part3OriginalHolomorphicBasisMass.lean` | 当前 HEAD；`d1703c256198dfa79ce155168b677f3367bc59c2` |
| 4 | `Part3OriginalRegularHolomorphicPacket.lean` | 历史 HEAD；`a7801abe3eebd425fcdbedc1f964d88913b85c6f` |
| 5 | `Part3PrintedHolomorphicRegularNorm.lean` | 历史 HEAD；`cdefdca0c1a495905da8dfa4905a9f3649ab1fe3` |
| 6 | `Part3OriginalHolomorphicFrickeBasis.lean` | 历史 HEAD；`d18c084b44aeeb77502adbe0b34fa57c57281142` |

当前 2–3 位于 `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/`。

历史 4 位于 `docs/source-only/20261113-resume/resume-balance-policy/r14_04/regular-sieve-next/`。

历史 5 位于 `docs/source-only/20261123-resume/ten-task-continuation/ImbalancedChen/`。

历史 6 位于 `docs/source-only/20261113-resume/resume-balance-policy/r14_04/regular-sieve-full-next/holomorphic-window-next/fricke-holomorphic-next/`。

本轮新增 Lean 验收祖先、F041 或 S1 根闭合：**0**。该结论覆盖本次有界读取，不声称全仓所有未读源码都不存在合适供应。
