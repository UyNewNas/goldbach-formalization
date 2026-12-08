# 原 S03 同权完整全纯基聚合：数学与范围复核

## 结论与机器状态

**数学与范围审查 PASS；未发现需要修改的数学或输入边界错误。** 当前候选按本轮准入，将上一轮实际 oldspace 比较聚合到同一固定权的既有完整 `formsBasis`，损失恰为

\[
\Xi^2 d(N)^3 d(A)^2.
\]

分解、展开、原 ABL 系数关系及原低层标量界保持显式。基能量不变性、有限分块求和、标量损失放大和最终实际能量比较均由代码推导，没有输入待证 packet 能量结论。

**当前机器状态：根节点回执确认严格编译 2/2 PASS、独立 kernel 核验 2/2 PASS、type/value 闭包审计 PASS；归档恢复尚待完成。** 严格编译任务为 `ebab7cf8819c412a938f2b3107e89a3e`；最终核验及审计任务为 `8be6a00b7d514ef4a4366c95b4825323`，状态 `succeeded`、exit 0。本审查员仅复核最终局部实现与源码快照，没有启动编译、核验器或远端写入，也没有修改生产证明；不把尚待完成的归档恢复报告为已完成。

根节点最终实测记录如下：

| 项目 | 结果 |
| --- | --- |
| 生产严格编译 | PASS，4.8004 秒 |
| 私有应用严格编译 | PASS，3.6655 秒 |
| 生产独立 kernel 核验 | PASS，11.0944 秒 |
| 私有应用独立 kernel 核验 | PASS，8.8878 秒 |
| type/value 闭包审计 | PASS，31.3044 秒 |
| 闭包 visited | 66,514 个声明 |
| typeRefs / valueRefs | 11,249 / 66,003 |
| unresolved | 0 |
| 项目声明 / 模块 | 146 / 16 |
| value-only 路径 | 14 |
| direct roots / cached bindings | 5 / 5 |
| 旧模块重编 | 0 |
| 公理 | `propext`、`Classical.choice`、`Quot.sound` |

本轮数学增量仍限定为 **1 个必要的固定权稿内祖先**；完整 F 公式、S1 闭合和 coverage 的增量均为 **0**。机器检查、缓存绑定与后续归档恢复不另计新数学。

根节点提供的 `.olean` SHA-256 为：生产 `4099040adf5ed338c25a89dd7482b363cef9f1450f78dbac864b1c7d122309f3`，应用 `14651254d35cef1675ff0961f4ba039fbbcf5be17a8740b60f0d2552fb05eb0c`。对象与机器日志由根节点归档；本审查员没有独立重放核验。

## 1. 审查快照与范围

基线：`7398c536b088551d4242dcf77ff7e2ffcfbae1e5`。本次只读取并核对：

| 文件 | 本次读取快照的 SHA-256 |
| --- | --- |
| `/workspace/scratch/acc6aae0afc9/b-holomorphic-assembly-20261209/Part3ActualHolomorphicPacketAssembly.lean` | `ae55c73ea5754c5313de3ab9310bdae5cdb5c9c05bd00cdf7ac11ee4b684e4c7` |
| `/workspace/scratch/acc6aae0afc9/b-holomorphic-assembly-20261209/HolomorphicAssemblyApplicationCheck.lean` | `ea9f49ba42dec77ebea27e5b65113fe5089efa83e74cc400c94d1f9b61e96ace` |

原实际依赖身份沿用同目录 `ADMISSION_REVIEW.md` 中对已接受 `Part3ActualHolomorphicOldspacePacket.lean` 与 `Part3OriginalHolomorphicPeterssonSpace.lean` 的核对。本次没有扩大源码搜索或重读历史审计集合。

## 2. 实际空间与完整基没有被替换

生产模块位于既有命名空间 `ImbalancedChen.Part3.ActualHolomorphicPacket20261209`，导入上一轮实际 oldspace 模块。

`formsBasis_packet_eq_sum_oldspaces` 的左侧直接使用

```lean
packetMap N j A J b (formsBasis N (j + 1) k)
```

因此求和索引是原 `BasisIndex N (j + 1)`，即原实际 Forms 有限维空间的完整基索引，不是任意替代谱标签。最终公用声明 `holomorphic_formsBasis_packet_le` 的两侧也均固定为这一既有完整基。

分块输入 `S a` 是同一实际 `Forms N (j + 1)` 的子空间，`e a` 是 `S a` 的完整正交基。拼接基通过

```lean
fun p : Σ a, ι a => (e p.1 p.2 : Forms N (j + 1))
```

字面定义。`hOrth` 和 `hSpan` 只断言这些实际向量正交并张成同一 Forms 空间；`OrthonormalBasis.mk` 在内部构造拼接基，`hB` 从该构造的计算性质得到逐向量识别。

这里的 `hB` 是证明得到的实际 Forms 等式，不是输入的自由 Fourier 行匹配。既没有新 `hRowsMatch`，也没有用部分正交族冒充完整基。整个模块继续使用原未缩放 Petersson 内积及其子空间范数。

## 3. 有限基能量不变性

私有 `forms_linearMap_basis_energy_eq` 的两组基都在同一实际 `Forms N r` 上，评价同一个复线性泛函 `L`。

代码在原有限维空间中将 `L` 转为连续线性泛函，并通过已有 Riesz 同构取得 `z`，随后证明

\[
\langle z,x\rangle=L(x).
\]

对两组完整正交基分别使用有限 Parseval，均得到能量 `‖z‖²`，从而证明严格相等。这里使用的是已有有限维性及标准内积空间定理；没有新增连续性、Riesz 表示或外部谱理论前提。

这一写法与原复内积约定相容。泛函仍然是复线性的，上一轮展开中的 `ξ` 不被额外共轭。Riesz 对偶所需的共轭处理由既有同构及明确的 `heval` 等式承担。

最终实现仅在 `heval` 的 `simp only [z, InnerProductSpace.toDual_symm_apply]` 后补上 `rfl`，关闭 `L.toContinuousLinearMap` 作用与原 `L x` 之间的定义等式。这是同一个实际线性泛函的表示收尾，没有增加输入或改变数学结论。本审查已复读该处，并重算生产及未改动应用的源码 SHA-256，均与根节点严格编译回执一致。

`formsBasis_packet_eq_sum_oldspaces` 把该能量不变性应用于原实际 `packetMap`，再用有限 sigma 求和得到

\[
\sum_k|L_A(B_k)|^2
 =\sum_a\sum_i|L_A(e_{a,i})|^2.
\]

这里没有三角不等式损失，没有无穷和、积分交换或谱收敛前提。它对 `A=1` 使用同一完整分解，不改变 `J,b`。

## 4. 原标量损失准确为三次 level 除数成本

私有 `oldspace_divisor_loss` 只消费原低层输入：

- `0 ≤ Xi` 与每个展开系数 `‖ξ i d‖ ≤ Xi`；
- `card ι ≤ d(N)`；
- `card τ ≤ d(N)`。

代码先证明

\[
\sum_i\sum_d|\xi(i,d)|^2
\le |\iota|\,|\tau|\,\Xi^2,
\]

再使用

\[
|\tau|\,|\iota|\,|\tau|\le d(N)^3.
\]

因此上一轮每块损失恰好满足

\[
|\tau|\left(\sum_{i,d}|\xi(i,d)|^2\right)d(A)^2
\le\Xi^2 d(N)^3 d(A)^2.
\]

全部乘法放大均乘以已证明非负的量；平方展开系数界使用 `0 ≤ ‖ξ i d‖ ≤ Xi`，基数经自然数转实数保持非负。原全纯 `lam` 界以 `d(A)` 代入上一轮的 `Λ`，没有误用 Maass 的 `A^(7/64)`，也没有在本轮添加不必要的 `A^(7/32)` 或进行 `δ` 吸收。

损失不含 oldspace 块数 `card ν`，也不含 `card J` 或频率位置。没有新增最大值接口或用块损失总和替代原统一标量界。

## 5. 公用证明确实消费上一轮实际定理

`holomorphic_formsBasis_packet_le` 先用精确分块等式分别改写 `A` 和 `1` 两侧的完整基能量，然后逐块明确调用

```lean
holomorphic_oldspace_packet_le N j (S a) (e a) (f a) (hf a)
  (ξ a) (hExpand a) A hA hAN (lam a)
  (A.divisors.card : ℝ) (hLam a) (hABL a) J b hJ
```

每块 reduced 能量是范数平方的有限和，非负；故可用上一节的同一标量界放大该块右侧并求和。最终完整基结论来自这些真实证明，没有重新把每块相对能量界当作公用假设。

实际 `packetMap`、原 cusp-one 矩阵、printed 系数、频率 `A*n` 与原正号去相位全部复用上一轮接受源码。原未去相位 `hABL` 仍在 `sieveCoeff` 上陈述；原相位抵消与同一 packet 恒等式继续由上一轮定理的证明负责。

## 6. 输入量词与统一性边界

公用签名的次序符合本轮准入：

1. `Xi,hXi` 在 level、权、oldspace 数据及 packet 之前；
2. `N,j`、完整分解 `S,e,hOrth,hSpan`、单位 dilation `f,hf` 和展开 `ξ,hExpand` 在 `A,J,b` 之前；
3. 原 `hCoeff`、`hCardBasis`、`hCardDilations` 只约束上述实际分解数据；
4. `A>0`、`A.Coprime N` 固定后，给出 `lam`、原 `hLam` 和对所有允许频率的原 `hABL`；
5. 最后才给同一任意有限 `J`、同一任意复系数 `b` 及 `hJ`。

`lam a d` 不依赖 `n,J,b`。`hABL` 的频率条件保持 `0<n` 与 `n.Coprime A`，并不只对事后挑选的 packet 给出一个等价恒等式。

`Xi` 是显式参数，不是本模块证明存在的绝对常数。它在所有原 level、权和块上的统一来源仍由原已登记经典结论的实际实例提供；签名次序不能被报告成已经构造了这一外部实例。同理，代码没有声称已经构造原 oldspace 分解或原 dilation 数据。

所有新增几何与标量前提都不含 packet 能量。没有新的 `RawInput` 结构、自由行识别、目标型能量假设或八字段合同变更。

## 7. 私有原贡献应用

`checked_original_holomorphic_formsBasis_cut` 消费上述公用定理，并将结论展开成字面的原 Fourier 有限和。它保留：

- 原同一完整 `formsBasis N (j + 1)`；
- 两侧相同的有限 `J,b`；
- 原正号 `e(-A*n/N)` 与 reduced `e(-n/N)`；
- 原 `sqrt ((2*j+1)! / (4*pi)^(2*j+1))` printed 常数；
- 原非负权 `1/(2*pi)`；
- 同一固定权 `k=2*j+2` 的 cut `|k-1| ≤ V`，包括端点。

命中 cut 时，证明乘以非负 `1/(2*pi)` 并只交换标量乘法的位置；未命中时两侧均为零。`V` 可以是任意实数，这一条件式有限比较不需要额外高度假设。

该应用覆盖同一权的完整正号全纯贡献，较上一轮的单 oldspace 应用有真实聚合增量。它没有构造完整 `H` 测度，也没有断言所有权、所有符号或整个 M/H 离散能量已完成。

## 8. 明确保留的全局义务

完整 S03/F041 仍保留以下原义务：

- 原经典完整分解、归一化 dilation、展开、统一 `Xi` 与 Hecke/ABL 结论的实际来源实例；
- 原 `RH` 标签、实际 Fourier 行及其谱测度与当前 Forms 数据的完整识别；
- 跨全纯权的原求和与截断组装、其他符号分支和 Maass 部分；
- 严格正 `δ` 下的除数吸收，以及原所有参数之前固定的最终 `CR`；
- 完整 `hDiscretePacket`，接回原 `ClassicalInputs.regularPacket` 和原 F041 消费者。

这些原输入可按授权显式保留，不要求本轮证明外部谱定理本体。本候选没有转向 S04 或 S2，也没有扩大原八字段接口。两个公用声明与若干私有 helper 共同服务于一个同权完整基聚合祖先，不能分别重复计为完整公式或覆盖增量。
