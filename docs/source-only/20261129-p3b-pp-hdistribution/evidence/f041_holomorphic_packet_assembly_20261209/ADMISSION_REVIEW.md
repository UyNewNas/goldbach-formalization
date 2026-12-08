# 原 S03 同权全纯 oldspace 聚合：有界准入审查

基线：`7398c536b088551d4242dcf77ff7e2ffcfbae1e5`。范围：主线 B，原 S03，固定 level 与固定全纯权的正号贡献。

## 1. 准入结论

**建议准入，限于以下一个必要稿内祖先：**把已接受的 `holomorphic_oldspace_packet_le` 逐块应用到原实际全纯 Forms 的有限 oldspace 分解，证明 Fourier packet 能量的基不变性及有限分块求和，最终输出到既有 `formsBasis N (j + 1)`，损失为原稿式 (3) 所给低层数据导出的

\[
C_H=\Xi^2\,d(N)^3\,d(A)^2.
\]

只接受原子空间、各块正交基、拼接的正交性与完备性，以及原 dilation/展开/逐频率 ABL/标量基数界作为显式经典数据。相对 packet 能量比较、基能量相等与聚合结果必须在本轮推导，不可作为输入。

本次只作准入审查，**新增 Lean 证明、编译验收、完整 F 公式、S1 闭合和 coverage 均为 0**。若后续完成上述目标，只计一个必要稿内祖先，不能据此关闭完整 S03 或 F041。

## 2. 为什么这是必要的原稿步骤

`PACKET_APPLICATIONS.md` 第 4 节要求在原谱族上相加。上一轮只证明一个实际子空间 `S` 的比较；其输入正交基是该 `S` 的基，并不是当前完整 `Forms` 的既有 `formsBasis`。在固定权内，不同正交基给出同一个完整 Fourier packet 能量，是连接两者所需的稿内事实。

直接把所有 dilation 拼成一个大列表，再把上一轮定理用于 `S = ⊤`，可能把总 dilation 数引入损失，额外产生 oldspace 块数成本。正确步骤是先逐块取得原统一损失，再对原块求和，并用精确的基不变性转回既有完整 `formsBasis`。这样没有 `card ν` 或 `card J` 的新因子。

因此这不是把目标不等式换一种名字，也不要求重新证明外部谱分解定理。本轮要证明的内容是：原经典分解数据如何作用于同一实际 Fourier 泛函和原完整有限能量。

## 3. 当前实际供应与有界源码身份

本轮仅额外读取以下两个当前 Lean 源，均先确认存在于 `b-next/current-source-index.json`，且本地接受源码的 Git blob 与该索引一致；没有重新读取前轮 16 个审计源，也没有新增历史源码搜索或远端 fetch。

| 当前源码 | 索引 / 本地重新计算的 Git blob | 直接供应 |
| --- | --- | --- |
| `/workspace/scratch/acc6aae0afc9/b-oldspace/accepted/src/ImbalancedChen/Part3ActualHolomorphicOldspacePacket.lean` | `12293a894f7713c1528b33852ade4a2886a990e7` | 实际 `printedCoeffMap`、`packetMap`、字面展开和已接受的 `holomorphic_oldspace_packet_le`。 |
| `/workspace/scratch/acc6aae0afc9/b-oldspace/accepted/src/ImbalancedChen/Part3OriginalHolomorphicPeterssonSpace.lean` | `cec70692fb1d6480994d25c3f7bdd6d4e93f9ace` | 实际 `Forms`、未缩放 Petersson 内积、有限维性、`BasisIndex`、完整 `formsBasis` 与 `basis_complete`。 |

两个源码的 SHA-256 分别为：

- `fd6d7db9adab7d5baf96b5e41a7b048c686a26c301834f5259bdd88c84db7bf2`
- `f26c786bd3ccad9076f5c56cdb4f8a380f172f7df172c3ee46ece99efb0f7294`

索引基线与本轮基线一致，源码前缀为 `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen`。以上仅为本轮源字节核对，不是新的 Lean 编译验收。

另读取原推导 `/workspace/scratch/acc6aae0afc9/b-advance/PACKET_APPLICATIONS.md`、上一轮 `/workspace/scratch/acc6aae0afc9/b-oldspace/ADMISSION.md`，并用前轮审计的 `SOURCE_BINDINGS.json` 确认 16 源排除清单。没有复查这些 16 个 Lean 正文。

## 4. 最小精确分解输入

令

\[
E=\texttt{Forms N (j+1)},\qquad B=\texttt{formsBasis N (j+1)}.
\]

`N : ℕ` 带 `[NeZero N]`，`j : ℕ`；所有范数和正交性固定为原 scoped Petersson 实例。原分解数据可以用普通参数表达，无须新增 `RawInput` 结构：

```lean
{ν : Type*} [Fintype ν]
(ι τ : ν → Type*)
[∀ a, Fintype (ι a)] [∀ a, Fintype (τ a)]
(S : ν → Submodule ℂ (Forms N (j + 1)))
(e : ∀ a, OrthonormalBasis (ι a) ℂ (S a))
```

在证明内把拼接向量**定义**为实际 Forms 中的向量：

```lean
let v : (Sigma ι) → Forms N (j + 1) :=
  fun p => (e p.1 p.2 : Forms N (j + 1))
```

最小完备分解结论为：

```lean
(hOrth : Orthonormal ℂ v)
(hSpan : Submodule.span ℂ (Set.range v) = ⊤)
```

这两项准确表达原拼接基在同一实际空间中正交且完备，完全不提 Fourier 行、packet、`A,J,b` 或相对能量。从它们在内部构造拼接完整正交基，再证明所需基能量相等。各块间正交及 `iSup S = ⊤` 也可导出这两项，但没有必要为当前目标增加第二套分解接口。

上述是精确的建议类型形状，尚未作为 Lean 文件编译。`v` 应为内部定义或签名中的字面表达式；不能把它改成一个无约束的新函数族。

### 为什么这不是自由 `hRowsMatch`

拼接的每个向量按定义就是 `e a i` 经原 `S a` 包含映射得到的实际 cusp form。Fourier 值由已有 `packetMap` 评价该向量，识别发生在实际 Forms 层，不能任意另选行。

若确需由外部数据直接给出一个拼接 `OrthonormalBasis`，只能同时给出它与这些实际 Forms 向量的逐向量等式，再消去该额外表示；不得用待证 Fourier 能量相等或任意行族匹配替代这种识别。推荐上面的字面 `v`、`hOrth`、`hSpan` 形式，避免此冗余。

## 5. 原低层标量界与每块输入

每块继续使用上一轮相同的实际参数：

```lean
(f : ∀ a, τ a → S a)
(hf : ∀ a d, ‖f a d‖ = 1)
(ξ : ∀ a, ι a → τ a → ℂ)
(hExpand : ∀ a i, e a i = ∑ d, ξ a i d • f a d)
```

原稿式 (3) 的统一低层结论保留为：

```lean
(Xi : ℝ) (hXi : 0 ≤ Xi)
(hCoeff : ∀ a i d, ‖ξ a i d‖ ≤ Xi)
(hCardBasis : ∀ a, Fintype.card (ι a) ≤ N.divisors.card)
(hCardDilations : ∀ a, Fintype.card (τ a) ≤ N.divisors.card)
```

固定原 `A > 0`、`A.Coprime N` 后，保留全纯分支的原 Hecke 因子及其界：

```lean
(lam : ∀ a, τ a → ℂ)
(hLam : ∀ a d, ‖lam a d‖ ≤ (A.divisors.card : ℝ))
```

以及原未去相位 ABL 关系，逐块逐 dilation 的类型与上一轮完全相同：

\[
\rho_{f_{a,d}}(An)
 =\lambda_{a,d}\,e((A-1)n/N)\rho_{f_{a,d}}(n),
\quad n>0,\ (n,A)=1,
\]

其中 `ρ` 始终是原 `sieveCoeff N ... (j+1) ... cuspOneMatrix`，不是任意系数函数。相位取消、printed 规范化和同一有限 `J,b` 的 packet 恒等式直接复用上一轮证明。

`Xi` 是原 ABL 展开系数界的统一常数，其来源需在所有 level、权、块、`A,J,b` 之前固定；本轮不证明原 ABL 定理本体，也不以一个逐 packet 选择的 `Xi` 冒充原统一性。分解、`f,ξ` 固定在 `A,J,b` 之前；`lam` 与其对所有允许频率的关系在 `J,b` 之前固定。`J,b` 保留原任意有限范围，`n ∈ J` 仍要求正且与 `A` 互素。

这些输入只涉及实际向量、展开、基数、单个复标量及逐频率关系；没有任何目标能量表达式。因此它们符合原已登记外部结论显式参数的边界。该审查没有声称当前仓库已有一个把全部这些原经典数据实例化的 Lean 值。

## 6. 唯一推荐的精确目标及推导

记 `L_A = packetMap N j A J b`，`L_1 = packetMap N j 1 J b`。本轮应在内部先证明精确等式

\[
\sum_{i:\mathrm{BasisIndex}\ N\ (j+1)}|L_A(B_i)|^2
 =\sum_a\sum_{i:\iota_a}|L_A(e_{a,i})|^2.
\tag{A}
\]

`A = 1` 的等式相同。它来自有限完整正交基间的能量不变性与有限 sigma 求和，没有测度极限、无穷求和或新谱定理。

有限基不变性的一个直接证明是：对同一复线性泛函 `L`，在已有完整基 `B` 上定义表示向量 `u_L = ∑ i, conj (L (B i)) • B i`，由原复内积约定得到 `L x = inner ℂ u_L x`，再对两组完整正交基使用有限 Parseval。该表示向量中的共轭来自内积第一变量的共轭线性；原展开系数 `ξ` 经 `L` 传出时仍是 `ξ`，不能额外共轭。也可复用现有有限正交基相关引理；不需要新增连续性或 Riesz 表示的外部假设。

对每块应用已接受的 `holomorphic_oldspace_packet_le`，取其 `Λ = (A.divisors.card : ℝ)`。再由低层标量界证明

\[
\begin{aligned}
|\tau_a|\sum_{i,d}|\xi_a(i,d)|^2\,d(A)^2
&\le |\tau_a|\,|\iota_a|\,|\tau_a|\,\Xi^2 d(A)^2\\
&\le \Xi^2d(N)^3d(A)^2.
\end{aligned}
\tag{B}
\]

把每块右侧 reduced 能量乘以同一个非负常数后相加，最后用 (A) 的两次等式，得到应交付的实际完整基结论

\[
\boxed{
\sum_i\left|\texttt{packetMap N j A J b}(B_i)\right|^2
\le \Xi^2d(N)^3d(A)^2
\sum_i\left|\texttt{packetMap N j 1 J b}(B_i)\right|^2.}
\tag{C}
\]

公用结论的两侧都必须字面固定到原 `formsBasis N (j + 1)`；不能只停在任意给定的替代正交基。内部可有通用有限引理，但最终必须被这个实际 Forms/Fourier 结论消费。

推荐直接使用原式 (3) 标量基数界路线。它较另造有限块损失的最大值路线更贴近原推导，并避免后续再增加一次最大值放大。当前不新增最大值接口，也不以块损失总和代替统一界。

最小实际应用检查可将 (C) 乘以原非负 `1/(2*pi)` 并保留同一固定权的 cut `|(2*j+2)-1| ≤ V`，展开为原正号 printed Fourier 有限和。这恰好是同权完整全纯贡献，不扩到所有权或其他谱分支。

## 7. 保留 OPEN 的边界与拒绝条件

本目标完成后仍需保留：原经典分解和参数的实际全谱来源实例、原 `RH` 标签及其测度识别、所有权的原求和/截断组装、其他符号分支、Maass 部分、严格正 `δ` 下的除数吸收、统一最终 `CR`、完整 `hDiscretePacket` 以及原 F041 消费者的离散输入闭合。已接受的连续谱供应不在本轮重做。

本轮不触及 S04、异常权、S2、外部谱定理本体或原八字段接口。

以下改动应拒绝准入：

- 公用前提直接要求每块 packet 能量界、完整能量相等或最终 (C)。
- 把字面实际 `v` 换成任意 Fourier 行族，再用自由 `hRowsMatch` 连接。
- 给出不保证覆盖原 Forms 的部分正交族，却把其能量称为完整 `formsBasis` 能量。
- 仅交付一个未由实际 Forms/Fourier 消费的泛型基变换引理。
- 引入 `card ν`、`card J` 损失，或者在 `J,b` 之后选择原统一标量界。
- 将当前条件式实际祖先报告成外部谱数据已全部构造、完整 S03/F041 已闭合，或新增完整 F 公式/数值覆盖。

这些约束下，候选是原第 4 节聚合所需的真实稿内步骤，建议继续实施；本审查不包含新证明框架或编译承诺。
