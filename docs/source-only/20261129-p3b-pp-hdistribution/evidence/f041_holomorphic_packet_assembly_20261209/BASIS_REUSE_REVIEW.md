# 原同权全纯 Forms 的基不变性与有限 oldspace 汇总

状态：**有界复用审查完成；候选源码已写，尚未编译验收。**
本轮只把同一个实际有限 Fourier 泛函，从原实际全空间的 `formsBasis`
精确转到有限 oldspace 正交基的拼接。原单块 Cauchy–Parseval 比较直接调用
上一轮公开 `holomorphic_oldspace_packet_le`；不重证该引理。

## 1. 读取范围与源身份

只读取以下四份指定项目源，以及协调者提供的固定 Mathlib `PiL2.lean`
相关 API。项目源字节身份由本地实际文件计算：

| 项目源 | Git blob | SHA256 |
| --- | --- | --- |
| `Part3OriginalPeterssonPretrace.lean` | `3885229e97d8c5f1b9e1aed42aafee3aa8b07ad1` | `9245d9a7b33c26736771dfb81ca7b171d2b100054831ad96f5976787f878d11a` |
| `Part3OriginalHolomorphicPeterssonSpace.lean` | `cec70692fb1d6480994d25c3f7bdd6d4e93f9ace` | `f26c786bd3ccad9076f5c56cdb4f8a380f172f7df172c3ee46ece99efb0f7294` |
| `Part3ActualHolomorphicOldspacePacket.lean` | `12293a894f7713c1528b33852ade4a2886a990e7` | `fd6d7db9adab7d5baf96b5e41a7b048c686a26c301834f5259bdd88c84db7bf2` |
| `PACKET_APPLICATIONS.md` | `61c933da76bd09fa506f2e2c49cf741e3f5733e8` | `b7efb8f6c0177bf8f9acfbfb4f215e6053dbe4fc96095b967206df4257c7ab9d` |

实际读取的文件：

- [Part3OriginalPeterssonPretrace.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-oldspace/accepted/src/ImbalancedChen/Part3OriginalPeterssonPretrace.lean)
- [Part3OriginalHolomorphicPeterssonSpace.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-oldspace/accepted/src/ImbalancedChen/Part3OriginalHolomorphicPeterssonSpace.lean)
- [Part3ActualHolomorphicOldspacePacket.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-oldspace/accepted/src/ImbalancedChen/Part3ActualHolomorphicOldspacePacket.lean)
- [PACKET_APPLICATIONS.md](sandbox:/workspace/scratch/acc6aae0afc9/b-advance/PACKET_APPLICATIONS.md)
- [固定 Mathlib PiL2.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-assembly-20261209/refs/PiL2.lean)，commit `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

`PACKET_APPLICATIONS.md` 是原源层推导记录。本审查采用其第 3–4 节的
数学目标，不把该旧记录中的历史状态当作本轮 Lean 验收状态。

## 2. 已有实际对象足够支付哪一步

原空间模块定义

```lean
Forms N r := CuspForm (levelGroup N) (2 * (r : ℤ))
formsBasis N r : OrthonormalBasis (BasisIndex N r) ℂ (Forms N r)
```

它已提供同一个未缩放 Petersson 内积、有限维实例以及完整正交基。
`formsBasis` 是该实际空间的 `stdOrthonormalBasis`，无须再另建全局全纯
谱对象。oldspace `S a` 的范数和内积由此实际空间继承。

原 Pretrace 已在 `Rvector` 和 `Rvector_evaluates` 中使用

```lean
(InnerProductSpace.toDual ℂ (Forms N r)).symm L.toContinuousLinearMap
InnerProductSpace.toDual_symm_apply
```

将一个实际线性 Fourier 泛函变成同一空间中的 Riesz 向量。有限维性已保证
该线性泛函的连续性，无需新增 continuity 参数。

旧 `full_basis_product` 针对 `frameR` 的 cross-cusp Gram 乘积，不能把它
直接当作 printed packet 的成品结论。本轮复用其已用到的 Riesz 机制，
直接处理上一轮的同一个 `packetMap`，因而没有频率规范化转换或新缩放因子。

上一轮 `packetMap N j A J b` 是原 printed 归一化与原 cusp-one 去相位的
复线性有限和。对固定 `N,j,A,J,b`，它在所有基中都是同一个线性映射。
这保证基转换不会改动 `J`、`b` 或 `J` 内的相消。

## 3. 最小数学恒等式

设 `E = Forms N (j+1)`。对 `L : E →ₗ[ℂ] ℂ`，令

\[
z_L=\operatorname{toDual}^{-1}(L),\qquad
\langle z_L,x\rangle=L(x).
\]

任意有限正交归一基 `B` 的 Parseval 恒等式给出

\[
\sum_i |L(B_i)|^2=\|z_L\|^2.
\]

因此不同基可以有不同的有限指标类型，平方和仍完全相等；不需要另证
指标集合的等势或手工构造置换。

对给定有限族实际子空间 `S a` 和各自的基 `e a`，设置

\[
v_{(a,i)}=(e_a(i):E).
\]

本轮采用协调者准入的两个最小原分解参数：

```lean
hOrth : Orthonormal ℂ
  (fun p : Σ a, ι a => (e p.1 p.2 : Forms N (j + 1)))
hSpan : Submodule.span ℂ
  (Set.range (fun p : Σ a, ι a => (e p.1 p.2 : Forms N (j + 1)))) = ⊤
```

它们只陈述实际向量的正交性与完备性，不涉及 Fourier 行或 packet 能量。
由 `OrthonormalBasis.mk hOrth hSpan.ge` 在证明内部构造拼接基，再以 Riesz
和有限 sigma 求和改写，得到精确恒等式

\[
\sum_{k\in\mathrm{BasisIndex}(N,j+1)}
  |L_A(\mathrm{formsBasis}_k)|^2
=\sum_a\sum_{i\in\iota_a}|L_A(e_a(i))|^2.
\]

`A=1` 时同一恒等式完全相同。这里甚至不需要频率正性或互素性；这些条件
只在调用上一轮的逐频率 ABL 去因子与 oldspace 比较时需要，保留原要求即可。

本次不追加 cross-orthogonality 到拼接 ONB 的另一个接口，也不另外证明
全局谱标签识别。两项几何输入的实际谱论供应仍属于原分解的未实例化内容。

## 4. 精确 Mathlib 复用与候选源码

固定 `PiL2.lean` 已确认以下声明：

```lean
OrthonormalBasis.sum_sq_norm_inner_left (b : OrthonormalBasis ι 𝕜 E) (x : E) :
  ∑ i, ‖inner 𝕜 x (b i)‖ ^ 2 = ‖x‖ ^ 2

OrthonormalBasis.mk
  (hon : Orthonormal 𝕜 v)
  (hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range v)) :
  OrthonormalBasis ι 𝕜 E

OrthonormalBasis.coe_mk hon hsp :
  ⇑(OrthonormalBasis.mk hon hsp) = v
```

特别注意 `mk` 接受 `⊤ ≤ span`，因此输入 `hSpan : span = ⊤` 应用
`hSpan.ge`；不是把 `hSpan` 本身直接传入。

候选文件为
[BasisAssemblyCandidate.lean](sandbox:/workspace/scratch/acc6aae0afc9/b-holomorphic-assembly-20261209/BasisAssemblyCandidate.lean)。
它只新增以下两个证明体，均位于既有
`ImbalancedChen.Part3.ActualHolomorphicPacket20261209` 命名空间：

1. 私有 `forms_linearMap_basis_energy_eq`：固定实际 `Forms N r`，通过
   `toDual_symm_apply` 和两次 `sum_sq_norm_inner_left` 得出任意两个 ONB
   对同一线性泛函的平方和相等。
2. `formsBasis_packet_eq_sum_oldspaces`：把上一项实例化到实际 `packetMap`
   与现有 `formsBasis`，在证明内部 `mk` 拼接基，最后以
   `Fintype.sum_sigma` 转为 oldspace 双重和。

第二项的证明骨架为：

```lean
let B : OrthonormalBasis (Σ a, ι a) ℂ (Forms N (j + 1)) :=
  OrthonormalBasis.mk hOrth hSpan.ge
have hB (p : Σ a, ι a) : B p = (e p.1 p.2 : Forms N (j + 1)) :=
  congrFun (OrthonormalBasis.coe_mk hOrth hSpan.ge) p
calc
  (∑ k, ‖packetMap N j A J b (formsBasis N (j + 1) k)‖ ^ 2) =
      ∑ p : Σ a, ι a, ‖packetMap N j A J b (B p)‖ ^ 2 :=
    forms_linearMap_basis_energy_eq N (j + 1) (formsBasis N (j + 1)) B
      (packetMap N j A J b)
  _ = ∑ a, ∑ i, ‖packetMap N j A J b (e a i : Forms N (j + 1))‖ ^ 2 := by
    simp only [hB, Fintype.sum_sigma]
```

候选未编译。`Fintype.sum_sigma` 的 import 使用指定的
`Mathlib.Algebra.BigOperators.Group.Finset.Sigma`，最终 elaboration 与严格
验收由协调者统一安排，本代理未执行远端命令。

## 5. 与下一步原统一损失的精确衔接

令

\[
c_a=\#\tau_a\left(\sum_i\sum_d|\xi_{a,i}(d)|^2\right)\Lambda_a^2,
\quad E_{1,a}=\sum_i|L_1(e_a(i))|^2\ge0.
\]

逐块直接调用已验收的 `holomorphic_oldspace_packet_le`，求和即有

\[
E_A(\mathrm{formsBasis})\le\sum_a c_a E_{1,a}.
\]

然后由原 ABL 系数、dilation 个数及全纯 Hecke 因子低层界，将每个 `c_a`
一致控制为原

\[
C=\Xi^2 d(N)^3 d(A)^2.
\]

用 `Finset.sum_le_sum` 和 `mul_le_mul_of_nonneg_right` 得到

\[
\sum_a c_a E_{1,a}\le C\sum_a E_{1,a}
=C E_1(\mathrm{formsBasis}).
\]

协调者负责这一步原统一损失的实例化。这里不采用有限最大值，也不把块常数
求和；后者会带来原目标没有的 oldspace 数量损失。没有任何原 packet 能量界
作为假设：每一块的比较来自上一轮公开 theorem 的 proof value。

同一个 `j` 对应同一个 `k=2*j+2`，因此后续乘原 `1/(2*pi)`，并附上原
`|k-1|≤V` 条件，不改变上述等式或比较。基不变性本身不引入额外高度、cusp、
频率或支撑长度因子。统一原常数必须在 `J,b` 之前给定；本轮等式对任意
`A,J,b` 成立，因此不会迫使常数依赖这些有限和。

## 6. 准入边界与验收要求

这是一个可实际消费的稿内有限维祖先：它消除“oldspace 比较如何返回现有
完整 formsBasis”的线性代数缺口。准入依据是最终目标直接使用现有实际
`Forms`、`formsBasis` 和 printed `packetMap`，并可在下一步证明值中真实消费
上一轮 oldspace 比较。

本轮不提供原 oldspace 分解、原 ABL coefficient 输入或统一低层界本体。
所读取四源没有把这些分解参数实例化为所有实际 `N,j` 的谱论 proof term。
也不识别原任意 `H` 标签族、不完成全权重和或 Maass 部分，不据此关闭
`hDiscretePacket`、S03、F041 或 S1。

下一步验收必须同时核实：实际新终端的 type/value 闭包消费
`formsBasis_packet_eq_sum_oldspaces`、旧 `holomorphic_oldspace_packet_le`
和原 `formsBasis`；最终两边仍是同一个实际完整 formsBasis、同一个任意
`J,b`、同一个 printed 归一化。旧实际空间及旧 Cauchy 证明的复用不计新增数学。
